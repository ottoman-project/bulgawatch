import re


def legacy_shader_program(root, *probes):
    shader = (root / 'src/shaders/video.yugo').read_text()
    # The production entry points moved to gpu. The old simulator uses the same
    # shader interfaces under render, alongside its device and draw helpers.
    shader = re.sub(
        r'\bgpu\.(VertexInfo|FragmentInfo|TextureRead|R32Float|Rgba16Float|Rgba32Float|LinearClampToEdge)\b',
        r'render.\1', shader)
    sources = ['import render', shader]
    for name in ('render_basics', *probes):
        sources.append((root / 'tests/probes' / (name + '.yugo')).read_text())
    return '\n'.join(sources)
