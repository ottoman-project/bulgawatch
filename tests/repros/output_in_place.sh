#!/bin/sh
# On macOS a rebuilt executable can be killed (137) while the old one runs.
# The second invocation checks whether the failure persists after the old one exits.
set -e
folder=$(mktemp -d); trap 'rm -rf "$folder"' EXIT; cd "$folder"
cat > slow.yugo <<'END'
import system
func main() -> Int { unsafe { let c = system.os_clock(); let _ = c.sleep(seconds: 2, nanoseconds: 0) }; return 0 }
END
echo 'func main() -> Int { return 0 }' > quick.yugo
"$1" -O0 -o program slow.yugo; ./program & sleep 0.5
"$1" -O0 -o program quick.yugo
[ "$2" = after ] && wait
during=0; ./program || during=$?
wait
later=0; ./program || later=$?
echo "$during $later"
