# OEIS

[Inicio](../README.md) · [Informe](Informe.md) · [Catálogo CSV](catalogo.csv) · [PDF](Demostraciones_OEIS.pdf) · [LaTeX](Demostraciones_OEIS.tex) · [Problemas para investigar](Pendientes.md)

## Resultados por tema

Cada enlace abre la ficha del resultado con su enunciado, alcance, certificado y antecedentes. Los métodos para [revisar Lean](#lean) y [repetir los cálculos](#verificaciones-independientes) están al final.

**Particiones, permutaciones y recurrencias**

- [A275972 · Cinco y seis partes, y avances para tamaños mayores](Informe.md#a275972) · Lean
- [A365658 · Clasificación de las filas positivas](Informe.md#a365658)
- [A100056 · La permutación áurea pierde en n = 5](Informe.md#a100056)
- [A371822 · Las pautas que faltan en la fila 17](Informe.md#a371822) · Lean y C++
- [A077653 · Una órbita par y no acotada](Informe.md#a077653)

**Divisibilidad y funciones aritméticas**

- [A081863 · Por qué 561 pasa una prueba de primalidad](Informe.md#a081863)
- [A110073 · Una familia exacta y una conjetura general refutada](Informe.md#a110073)
- [A381927 · Los mínimos en 15 y 16 coinciden](Informe.md#a381927) · Lean y Python
- [A387160 y A386430 · Un término común con A228058 y el papel del primo 2](Informe.md#a387160)
- [A279821 · Un coeficiente trinomial fuera de la lista](Informe.md#a279821)
- [A293190(ii) · Un intervalo donde 2z+3 siempre es compuesto](Informe.md#a293190ii)

**Cifras y escritura binaria**

- [A090287 · Un contraejemplo a la segunda conjetura de Wu](Informe.md#a090287)
- [A110408 y A110409 · Concatenaciones divisibles por 11](Informe.md#a110408-y-a110409)
- [A110734 y A110735 · Inserciones de cifras sin múltiplos](Informe.md#a110734-y-a110735)
- [A155005 · Cuántos divisores aparecen como subcadenas](Informe.md#a155005)
- [A277223 · Máximos 7 y 11 para la suma de cifras](Informe.md#a277223)
- [A073642 · El índice 11 rompe la cota logarítmica](Informe.md#a073642)
- [A373183 · Dos fallos de la conjetura 5](Informe.md#a373183)

**Representaciones de enteros**

- [A262945 · Dos pares únicos fuera de la lista](Informe.md#a262945)
- [A270594(i) · Cinco excepciones a la lista de unicidad](Informe.md#a270594i)
- [A270594(ii) · Dos polinomios que omiten el 6](Informe.md#a270594ii)

## Cómo leer el catálogo

El [CSV en UTF-8](catalogo.csv) tiene una fila por sucesión y resultado. Las rutas parten de este directorio. Varios resultados comparten certificado. La columna `teorema` señala una declaración principal del [registro](verificacion/lean.txt) y `evidencia` indica si la conclusión requiere además Python o C++.

La columna `left_to_solve_id` contiene el identificador de la ficha externa. Por ejemplo, [oeis-a365658](https://lefttosolve.com/p/oeis-a365658) trata la fila 60. Consulta `alcance_externo` antes de equiparar los resultados. Una celda vacía significa que no se encontró una ficha directa el 31 de diciembre de 2026.

Para comprobar que todos los certificados están en el catálogo y que sus teoremas figuran en el registro, ejecuta `python3 -m unittest discover -s tests -p 'test_catalogo.py'` desde la raíz.

## Lean

Con Elan y Lake instalados, descarga las dependencias fijadas y comprueba cada certificado en orden desde la raíz del repositorio.

```sh
lake exe cache get
./oeis/verificar-lean.sh
```

El archivo `lean-toolchain` fija Lean 4.36.0 y `lake-manifest.json` fija mathlib y sus dependencias. El script usa un hilo por ejecución y trata las advertencias de Lean como errores. Cada archivo informa las dependencias axiomáticas de sus teoremas principales mediante `#print axioms`. [Salida registrada](verificacion/lean.txt)

En [A275972 para seis partes](A275972/Six/README.md), el teorema `from_certificate` usa los axiomas habituales bajo una hipótesis de cálculo. `pivot_check` descarga esa hipótesis con `native_decide`, que añade confianza en el compilador. El certificado completo puede tardar varios minutos.

La verificación falla si no encuentra certificados, si falla la búsqueda de archivos o si Lean rechaza un certificado. Para probar el comportamiento del script sin instalar Lean, ejecuta `python3 -m unittest discover -s tests -p 'test_verificar_lean.py'` desde la raíz. Estas pruebas usan comandos simulados de Lake y Lean.

## Verificaciones independientes

Desde la raíz, ejecuta `python3 tests/test_oeis.py -v` con Python 3.10 o posterior para comparar la salida de los ocho programas de Python con el registro. Estas pruebas incluyen las dos búsquedas independientes de A381927.

Para [A275972](A275972/README.md), el [programa de Python](A275972/verify_five.py) comprueba una cota independiente con aritmética racional y contrasta los recuentos de 0 a 81 con una enumeración directa. El certificado de Lean comprueba una cota más ajustada sin usar Python.

Los [cálculos para seis partes](A275972/Six/README.md#reproducir) tienen su propia verificación de los [668 recuentos](A275972/Six/counts.csv) y las [doce diferencias](A275972/Six/lower.csv).

La salida registrada cubre las comprobaciones de Python y C++ ejecutadas al preparar la colección. [Salida de los programas](verificacion/calculos.txt)

| Resultado | Método y alcance |
| --- | --- |
| A277223 | [Python](A277223/verify.py) comprueba las dos cotas y enumera todos los multiplicadores dentro de ellas. |
| A090287 | [Python](contraejemplos/decimal/verify.py) comprueba las 216 clases del testigo y la conservación del residuo al aumentar la longitud en 24. |
| A155005 | [Python](A155005/check_witnesses.py) enumera subcadenas y comprueba divisores, fórmulas afines y testigos. |
| A373183 | [Python](contraejemplos/binario/c5.py) calcula los dos lados mediante permutaciones y recurrencias enteras. |
| A262945 y A270594(i) | [Python](contraejemplos/representaciones/verify_hits.py) enumera todas las representaciones de los siete índices mediante discriminantes y cotas enteras. |
| A270594(ii) | La [nota](contraejemplos/representaciones/A270594/README.md) incluye una comprobación Python por discriminantes. |
| A381927 | Los programas de [mínimos comunes múltiplos](contraejemplos/divisores/A381927/verify_lcm.py) y [valuaciones](contraejemplos/divisores/A381927/verify_valuations.py) descartan todo entero positivo menor que el testigo para el umbral de 15. El teorema Lean de los dos mínimos toma esta exclusión como hipótesis. [Prueba de cobertura](contraejemplos/divisores/A381927/README.md) |
| A371822 | El [programa C++20](contraejemplos/permutaciones/verify_A371822.cpp) verifica las 57120 continuaciones y reconstruye la regla voraz. Lean certifica el patrón ausente en la fila calculada y su reverso. |
| A110073 | Tres programas en C++17 y una comparación con las tablas de OEIS reproducen las búsquedas de la [nota](A110073/report.md). La comprobación hasta mil millones es finita. |
| A081863, A293190 y A365658 | La [nota de A081863](contraejemplos/binomiales/A081863.md) y los comentarios de [A293190](contraejemplos/primos/A293190_LinearPrimeInterval.lean) y [A365658](contraejemplos/particiones/A365658_positive_rows.lean) contienen comprobaciones de Python. |

Los programas en `A277223/` y `contraejemplos/decimal/cover.py` documentan búsquedas de candidatos. La prueba de maximalidad de A277223 está en el certificado Lean.

Para volver a compilar el documento usa LaTeX con las dependencias declaradas al inicio de la fuente.

```sh
cd oeis
latexmk -pdf -interaction=nonstopmode -halt-on-error Demostraciones_OEIS.tex
```
