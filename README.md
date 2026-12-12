# aimathproofs

Demostraciones y contraejemplos para sucesiones de la [OEIS](https://oeis.org/), con certificados en Lean 4.36.0 y comprobaciones independientes. Colección preparada con asistencia de IA.

[Índice y métodos](oeis/README.md) · [Resultados y antecedentes](oeis/Informe.md) · [PDF](oeis/Demostraciones_OEIS.pdf) · [Fuente LaTeX](oeis/Demostraciones_OEIS.tex) · [English](#english)

## Un contraejemplo en 216 casos

Toma el número **3638760318991**. Elige una cifra del 1 al 9 y escríbela el mismo número de veces a ambos lados. ¿Puede salir un primo? Para este número, el resultado siempre es compuesto. Los residuos se repiten cada 24 longitudes, así que basta comprobar 9 × 24 casos. La [demostración para A090287](oeis/contraejemplos/decimal/A090287_WuConjecture2.md) explica por qué.

Desde la raíz del repositorio, con Python 3.10 o posterior, ejecuta el ejemplo sin instalar paquetes.

```sh
python3 -I oeis/contraejemplos/decimal/verify.py
```

La salida esperada es `216 cases; gcd range 2..7950503`. Para repetir las siete comprobaciones de Python y compararlas con el [registro publicado](oeis/verificacion/calculos.txt), ejecuta el siguiente comando sin conexión.

```sh
python3 tests/test_oeis.py -v
```

Los [certificados Lean](oeis/README.md#lean) se comprueban por separado. El [informe](oeis/Informe.md) distingue los resultados formalizados de los cálculos finitos y las hipótesis pendientes.

## English

This collection pairs OEIS proofs and counterexamples with Lean certificates and independent computations. It was prepared with AI assistance.

Start with [Wu’s second conjecture](oeis/contraejemplos/decimal/A090287_WuConjecture2.md). Put any positive number of copies of the same nonzero digit on both sides of **3638760318991**. The result is always composite. The first command above checks all 216 digit and length classes. The [Lean proof](oeis/contraejemplos/decimal/A090287_WuConjecture2.lean) covers every positive length.

The second command runs seven offline Python checks against the recorded outputs using Python 3.10 or newer. To check the Lean certificates, install Elan and Lake, then run `lake exe cache get` and `./oeis/verificar-lean.sh` from the repository root. The first run needs network access for the pinned dependencies.
