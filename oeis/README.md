# OEIS

El documento incluye los argumentos matemáticos, el alcance de los certificados y los antecedentes conocidos. El informe enlaza también los resultados parciales y sus verificadores. [PDF](Demostraciones_OEIS.pdf) · [LaTeX](Demostraciones_OEIS.tex) · [Informe](Informe.md)

## Lean

Con Elan y Lake instalados, descarga las dependencias fijadas y comprueba cada certificado en orden desde la raíz del repositorio.

```sh
lake exe cache get
./oeis/verificar-lean.sh
```

El archivo `lean-toolchain` fija Lean 4.36.0 y `lake-manifest.json` fija mathlib y sus dependencias. El script usa un hilo por ejecución y trata las advertencias de Lean como errores. Cada archivo informa las dependencias axiomáticas de sus teoremas principales mediante `#print axioms`. [Salida registrada](verificacion/lean.txt)

La verificación falla si no encuentra certificados, si falla la búsqueda de archivos o si Lean rechaza un certificado. Para probar el comportamiento del script sin instalar Lean, ejecuta `python3 -m unittest discover -s tests -p 'test_verificar_lean.py'` desde la raíz. Estas pruebas usan comandos simulados de Lake y Lean.

## Verificaciones independientes

Desde la raíz, ejecuta `python3 tests/test_oeis.py -v` con Python 3.10 o posterior para comparar la salida de los siete programas de Python con el registro. Estas pruebas incluyen las dos búsquedas independientes de A381927.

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
