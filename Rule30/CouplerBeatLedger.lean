import Rule30.CouplerBeatTree

/-! Displacement certificate. Each row is indexed by the phase of
the first mismatch. Branches examine successive eastern neighbors.
The kernel checks every branch and every extension at its boundary. -/
namespace Rule30.Coupler.Beat.Wake
open Tree
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
set_option Elab.async false

private def row0 : Tree :=
  fork (leaf 0) (leaf 2)

private def row1 : Tree :=
  fork (leaf 0) (leaf 2)

private def row2 : Tree :=
  fork
    (fork
      (fork
        (fork (fork (leaf 17) (leaf 22)) (leaf 12))
        (fork
          (fork
            (fork
              (fork
                (leaf 7)
                (fork
                  (fork
                    (fork
                      (fork (fork (leaf 20) (leaf 40)) (leaf 22))
                      (fork (fork (leaf 27) (leaf 1043)) (leaf 1043)))
                    (fork (leaf 20) (fork (fork (leaf 20) (leaf 40)) (leaf 40))))
                  (fork
                    (fork
                      (fork (fork (leaf 40) (leaf 20)) (leaf 20))
                      (fork (fork (leaf 1043) (leaf 34)) (leaf 34)))
                    (fork (fork (fork (leaf 34) (leaf 1043)) (leaf 27)) (leaf 27)))))
              (fork (leaf 7) (fork (fork (leaf 7) (leaf 10)) (leaf 10))))
            (leaf 7))
          (leaf 7)))
      (leaf 2))
    (leaf 2)

private def row3 : Tree :=
  leaf 0

private def row4 : Tree :=
  fork
    (fork
      (fork
        (fork
          (leaf 0)
          (fork
            (fork
              (leaf 0)
              (fork
                (leaf 0)
                (fork
                  (fork
                    (leaf 0)
                    (fork (fork (fork (leaf 6) (leaf 0)) (leaf 6)) (leaf 6)))
                  (fork (fork (fork (leaf 6) (leaf 0)) (leaf 0)) (leaf 0)))))
            (fork
              (fork
                (fork
                  (fork
                    (fork (leaf 0) (fork (fork (leaf 0) (leaf 6)) (leaf 6)))
                    (leaf 0))
                  (leaf 0))
                (leaf 0))
              (leaf 0))))
        (leaf 0))
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork (fork (fork (leaf 17) (leaf 1053)) (leaf 12)) (leaf 10))
                  (fork
                    (leaf 17)
                    (fork
                      (fork (leaf 17) (leaf 41))
                      (fork (fork (leaf 41) (leaf 1053)) (leaf 1053)))))
                (leaf 5))
              (leaf 0))
            (leaf 0))
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (leaf 17)
                    (fork
                      (fork (fork (leaf 1053) (leaf 41)) (leaf 1053))
                      (fork (fork (leaf 1053) (leaf 24)) (leaf 24))))
                  (leaf 10))
                (fork
                  (fork
                    (fork (fork (fork (leaf 24) (leaf 1053)) (leaf 17)) (leaf 17))
                    (fork (leaf 24) (fork (fork (leaf 24) (leaf 1053)) (leaf 1053))))
                  (fork
                    (fork (fork (fork (leaf 1053) (leaf 24)) (leaf 24)) (leaf 12))
                    (leaf 12))))
              (fork
                (leaf 17)
                (fork
                  (fork (leaf 17) (fork (fork (leaf 24) (leaf 17)) (leaf 17)))
                  (fork
                    (fork (fork (leaf 17) (leaf 24)) (leaf 41))
                    (fork (fork (leaf 41) (leaf 17)) (leaf 17))))))
            (fork
              (fork
                (fork
                  (fork (fork (fork (leaf 17) (leaf 41)) (leaf 24)) (leaf 17))
                  (leaf 17))
                (leaf 5))
              (fork
                (leaf 5)
                (fork
                  (fork (leaf 5) (leaf 17))
                  (fork
                    (leaf 17)
                    (fork
                      (fork (leaf 17) (leaf 1053))
                      (fork (fork (leaf 1053) (leaf 24)) (leaf 24)))))))))
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 24) (leaf 1053)) (leaf 17)) (leaf 17))
                    (leaf 5))
                  (leaf 5))
                (leaf 17))
              (fork
                (fork (fork (fork (leaf 12) (leaf 24)) (leaf 17)) (leaf 12))
                (fork
                  (fork
                    (leaf 12)
                    (fork (leaf 10) (fork (fork (leaf 10) (leaf 30)) (leaf 30))))
                  (fork
                    (fork (fork (fork (leaf 30) (leaf 10)) (leaf 10)) (leaf 10))
                    (leaf 10)))))
            (leaf 0))
          (leaf 0))))
    (leaf 2)

private def row5 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (leaf 17)
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 1024) (leaf 44)) (leaf 43)) (leaf 34))
                    (leaf 29))
                  (leaf 29))
                (fork
                  (fork
                    (fork
                      (fork (fork (leaf 1024) (leaf 42)) (leaf 54))
                      (fork (fork (leaf 1024) (leaf 54)) (leaf 54)))
                    (fork (fork (fork (leaf 78) (leaf 1024)) (leaf 43)) (leaf 43)))
                  (fork
                    (fork (fork (leaf 43) (leaf 1024)) (leaf 37))
                    (fork (leaf 37) (fork (fork (leaf 37) (leaf 1024)) (leaf 1024))))))
              (fork
                (fork
                  (fork
                    (fork
                      (fork (fork (leaf 1024) (leaf 37)) (leaf 37))
                      (fork (fork (leaf 1024) (leaf 78)) (leaf 78)))
                    (fork
                      (fork (fork (leaf 54) (leaf 1024)) (leaf 49))
                      (fork (fork (leaf 49) (leaf 54)) (leaf 54))))
                  (leaf 32))
                (leaf 32))))
          (leaf 12))
        (leaf 7))
      (leaf 2))
    (leaf 2)

private def row6 : Tree :=
  leaf 0

private def row7 : Tree :=
  fork (leaf 0) (leaf 2)

private def row8 : Tree :=
  fork
    (fork
      (fork
        (fork (leaf 7) (leaf 9))
        (fork
          (leaf 14)
          (fork
            (fork (leaf 14) (leaf 19))
            (fork
              (fork
                (leaf 19)
                (fork
                  (fork (fork (fork (leaf 24) (leaf 28)) (leaf 28)) (leaf 24))
                  (leaf 24)))
              (fork
                (fork (fork (leaf 24) (leaf 28)) (leaf 29))
                (fork
                  (fork (leaf 29) (leaf 34))
                  (fork
                    (fork (leaf 34) (leaf 39))
                    (fork
                      (fork (leaf 39) (leaf 44))
                      (fork (fork (leaf 44) (leaf 1024)) (leaf 1024))))))))))
      (leaf 2))
    (leaf 2)

private def row9 : Tree :=
  leaf 0

private def row10 : Tree :=
  leaf 0

private def row11 : Tree :=
  leaf 0

private def row12 : Tree :=
  leaf 0

private def row13 : Tree :=
  leaf 0

private def row14 : Tree :=
  fork
    (fork
      (fork
        (leaf 0)
        (fork
          (leaf 0)
          (fork
            (fork
              (leaf 0)
              (fork
                (fork
                  (fork
                    (fork (leaf 0) (leaf 3))
                    (fork
                      (fork (fork (leaf 9) (leaf 0)) (leaf 9))
                      (fork (fork (leaf 9) (leaf 0)) (leaf 0))))
                  (leaf 0))
                (leaf 0)))
            (fork
              (fork
                (fork
                  (leaf 0)
                  (fork
                    (fork (fork (fork (leaf 0) (leaf 9)) (leaf 0)) (leaf 0))
                    (fork (leaf 0) (fork (fork (leaf 0) (leaf 3)) (leaf 3)))))
                (leaf 0))
              (leaf 0)))))
      (leaf 0))
    (fork
      (leaf 0)
      (fork
        (fork
          (leaf 0)
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 20) (leaf 27)) (leaf 1047)) (leaf 20))
                    (leaf 20))
                  (leaf 8))
                (leaf 8))
              (fork
                (fork
                  (fork
                    (fork (leaf 20) (leaf 44))
                    (fork (leaf 20) (fork (fork (leaf 20) (leaf 27)) (leaf 27))))
                  (leaf 20))
                (leaf 20)))
            (fork
              (fork
                (fork
                  (leaf 20)
                  (fork
                    (fork (fork (fork (leaf 27) (leaf 20)) (leaf 20)) (leaf 27))
                    (fork
                      (fork (leaf 27) (leaf 1047))
                      (fork (fork (leaf 1047) (leaf 44)) (leaf 44)))))
                (fork (fork (fork (leaf 13) (leaf 33)) (leaf 13)) (leaf 13)))
              (fork
                (fork
                  (fork (leaf 13) (fork (fork (leaf 33) (leaf 13)) (leaf 13)))
                  (leaf 15))
                (fork
                  (fork (leaf 15) (fork (fork (leaf 1047) (leaf 27)) (leaf 27)))
                  (fork (fork (fork (leaf 27) (leaf 1047)) (leaf 20)) (leaf 20)))))))
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork (fork (leaf 20) (leaf 1047)) (leaf 15))
                  (fork (fork (fork (leaf 13) (leaf 33)) (leaf 13)) (leaf 13)))
                (fork
                  (fork
                    (fork (fork (fork (leaf 44) (leaf 1047)) (leaf 27)) (leaf 20))
                    (fork (leaf 44) (fork (fork (leaf 44) (leaf 1047)) (leaf 1047))))
                  (fork
                    (fork (fork (fork (leaf 1047) (leaf 44)) (leaf 44)) (leaf 20))
                    (leaf 20))))
              (leaf 8))
            (leaf 3))
          (fork (fork (leaf 3) (leaf 0)) (leaf 0)))))

private def row15 : Tree :=
  leaf 0

private def row16 : Tree :=
  leaf 0

private def row17 : Tree :=
  leaf 0

private def row18 : Tree :=
  leaf 0

private def row19 : Tree :=
  leaf 0

private def row20 : Tree :=
  fork (leaf 0) (leaf 2)

private def row21 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (leaf 42) (fork (fork (leaf 1024) (leaf 62)) (leaf 62)))
                    (leaf 37))
                  (leaf 32))
                (leaf 27))
              (leaf 22))
            (leaf 17))
          (fork (leaf 12) (fork (fork (leaf 12) (leaf 16)) (leaf 16))))
        (leaf 7))
      (leaf 2))
    (leaf 2)

private def row22 : Tree :=
  leaf 0

private def row23 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork (leaf 1) (leaf 6))
          (fork
            (leaf 11)
            (fork
              (fork
                (leaf 11)
                (fork
                  (fork (fork (fork (leaf 21) (leaf 41)) (leaf 21)) (leaf 21))
                  (leaf 21)))
              (fork
                (fork
                  (fork
                    (leaf 21)
                    (fork (leaf 21) (fork (fork (leaf 21) (leaf 41)) (leaf 41))))
                  (leaf 23))
                (fork
                  (fork (leaf 23) (leaf 28))
                  (fork
                    (fork (leaf 28) (leaf 1036))
                    (fork (fork (leaf 1036) (leaf 31)) (leaf 31))))))))
        (leaf 0))
      (leaf 0))
    (fork
      (fork (fork (fork (leaf 6) (leaf 2)) (leaf 2)) (leaf 6))
      (fork
        (fork
          (leaf 6)
          (fork
            (fork
              (fork
                (fork (leaf 16) (leaf 28))
                (fork
                  (fork
                    (fork (fork (fork (leaf 41) (leaf 21)) (leaf 21)) (leaf 21))
                    (fork (fork (leaf 41) (leaf 21)) (leaf 21)))
                  (fork (fork (fork (leaf 21) (leaf 41)) (leaf 23)) (leaf 23))))
              (leaf 16))
            (leaf 16)))
        (fork
          (fork
            (fork
              (leaf 16)
              (fork
                (fork (fork (fork (leaf 23) (leaf 41)) (leaf 21)) (leaf 23))
                (fork
                  (fork
                    (leaf 23)
                    (fork (fork (fork (leaf 1036) (leaf 35)) (leaf 1036)) (leaf 1036)))
                  (fork (fork (fork (leaf 1036) (leaf 35)) (leaf 28)) (leaf 28)))))
            (leaf 11))
          (fork (fork (leaf 11) (leaf 6)) (leaf 6)))))

private def row24 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork (leaf 1) (leaf 6))
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (leaf 23)
                    (fork (leaf 30) (fork (fork (leaf 30) (leaf 1041)) (leaf 1041))))
                  (leaf 18))
                (fork
                  (leaf 16)
                  (fork
                    (leaf 16)
                    (fork (leaf 16) (fork (fork (leaf 16) (leaf 36)) (leaf 36))))))
              (fork
                (leaf 23)
                (fork
                  (fork (leaf 23) (fork (fork (leaf 1041) (leaf 47)) (leaf 47)))
                  (fork
                    (fork (fork (leaf 47) (leaf 1041)) (leaf 30))
                    (fork (fork (leaf 30) (leaf 23)) (leaf 23))))))
            (fork
              (fork
                (fork
                  (fork (fork (fork (leaf 23) (leaf 30)) (leaf 1041)) (leaf 23))
                  (leaf 23))
                (leaf 11))
              (leaf 11))))
        (leaf 1))
      (leaf 0))
    (fork
      (leaf 2)
      (fork
        (fork
          (leaf 2)
          (fork
            (fork
              (fork
                (fork
                  (leaf 2)
                  (fork
                    (fork (fork (fork (leaf 12) (leaf 2)) (leaf 2)) (leaf 12))
                    (fork (fork (leaf 12) (leaf 2)) (leaf 2))))
                (leaf 2))
              (leaf 2))
            (leaf 2)))
        (fork
          (fork
            (fork
              (leaf 2)
              (fork
                (leaf 2)
                (fork
                  (fork
                    (leaf 2)
                    (fork (fork (fork (leaf 6) (leaf 2)) (leaf 6)) (leaf 6)))
                  (fork
                    (fork (fork (leaf 6) (leaf 2)) (leaf 2))
                    (fork
                      (fork (leaf 2) (leaf 12))
                      (fork (fork (leaf 12) (leaf 2)) (leaf 2)))))))
            (leaf 2))
          (leaf 2))))

private def row25 : Tree :=
  fork
    (fork
      (fork
        (fork
          (leaf 0)
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (leaf 0) (leaf 7)) (leaf 0))
                    (fork (leaf 0) (fork (fork (leaf 0) (leaf 1)) (leaf 1))))
                  (leaf 0))
                (leaf 0))
              (fork
                (fork
                  (fork
                    (fork (leaf 0) (fork (fork (leaf 0) (leaf 7)) (leaf 7)))
                    (leaf 0))
                  (leaf 0))
                (fork
                  (fork (leaf 0) (leaf 1))
                  (fork (fork (leaf 1) (leaf 0)) (leaf 0)))))
            (fork
              (fork
                (fork
                  (fork (fork (leaf 0) (leaf 1)) (leaf 0))
                  (fork (leaf 0) (fork (fork (leaf 0) (leaf 7)) (leaf 7))))
                (leaf 0))
              (leaf 0))))
        (leaf 0))
      (leaf 0))
    (leaf 2)

private def row26 : Tree :=
  fork (leaf 0) (leaf 2)

private def row27 : Tree :=
  fork (leaf 0) (leaf 2)

private def row28 : Tree :=
  fork (leaf 0) (leaf 2)

private def row29 : Tree :=
  fork
    (leaf 0)
    (fork
      (fork
        (fork
          (fork
            (leaf 12)
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 22) (leaf 17)) (leaf 22)) (leaf 14))
                    (leaf 14))
                  (leaf 14))
                (fork
                  (fork (fork (fork (leaf 22) (leaf 17)) (leaf 22)) (leaf 22))
                  (fork
                    (fork (leaf 22) (leaf 14))
                    (fork (leaf 14) (fork (fork (leaf 14) (leaf 22)) (leaf 22))))))
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 22) (leaf 14)) (leaf 14)) (leaf 22))
                    (fork (fork (leaf 22) (leaf 17)) (leaf 17)))
                  (leaf 14))
                (leaf 14))))
          (fork
            (fork (leaf 22) (leaf 27))
            (fork
              (fork (leaf 27) (leaf 32))
              (fork
                (fork (leaf 32) (leaf 37))
                (fork
                  (fork (leaf 37) (leaf 42))
                  (fork
                    (fork (leaf 42) (fork (fork (leaf 93) (leaf 1024)) (leaf 1024)))
                    (fork (fork (fork (leaf 1024) (leaf 57)) (leaf 47)) (leaf 47))))))))
        (leaf 9))
      (fork (fork (leaf 9) (leaf 7)) (leaf 7)))

private def row30 : Tree :=
  leaf 0

private def row31 : Tree :=
  leaf 0

private def row32 : Tree :=
  leaf 0

private def row33 : Tree :=
  fork
    (fork
      (fork
        (fork (leaf 4) (leaf 9))
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork (leaf 24) (leaf 26))
                  (fork
                    (fork (fork (fork (leaf 38) (leaf 1030)) (leaf 55)) (leaf 38))
                    (fork (fork (leaf 38) (leaf 31)) (leaf 31))))
                (leaf 19))
              (leaf 19))
            (fork
              (fork (fork (fork (leaf 26) (leaf 24)) (leaf 24)) (leaf 26))
              (fork
                (fork (leaf 26) (leaf 31))
                (fork
                  (fork
                    (leaf 31)
                    (fork
                      (fork (leaf 1030) (leaf 41))
                      (fork (fork (leaf 41) (leaf 55)) (leaf 55))))
                  (fork
                    (fork (fork (fork (leaf 55) (leaf 41)) (leaf 1030)) (leaf 34))
                    (leaf 34))))))
          (fork
            (fork
              (fork
                (fork (fork (fork (leaf 34) (leaf 1030)) (leaf 31)) (leaf 26))
                (fork
                  (leaf 24)
                  (fork
                    (fork (leaf 24) (fork (fork (leaf 29) (leaf 44)) (leaf 44)))
                    (fork (fork (fork (leaf 44) (leaf 29)) (leaf 24)) (leaf 24)))))
              (leaf 14))
            (leaf 14))))
      (leaf 0))
    (fork
      (leaf 0)
      (fork
        (fork
          (leaf 0)
          (fork (fork (fork (fork (leaf 0) (leaf 2)) (leaf 2)) (leaf 0)) (leaf 0)))
        (fork (fork (fork (leaf 0) (leaf 2)) (leaf 0)) (leaf 0))))

private def row34 : Tree :=
  fork
    (fork
      (fork
        (fork (leaf 4) (leaf 9))
        (fork
          (leaf 14)
          (fork
            (fork
              (leaf 14)
              (fork
                (fork
                  (fork
                    (fork (leaf 26) (leaf 33))
                    (fork (leaf 50) (fork (fork (leaf 50) (leaf 1035)) (leaf 1035))))
                  (leaf 26))
                (leaf 26)))
            (fork
              (fork
                (fork
                  (leaf 26)
                  (fork
                    (fork (fork (fork (leaf 1035) (leaf 50)) (leaf 50)) (leaf 1035))
                    (fork (fork (leaf 1035) (leaf 33)) (leaf 33))))
                (leaf 21))
              (fork
                (fork
                  (leaf 21)
                  (fork
                    (leaf 19)
                    (fork
                      (fork (leaf 19) (leaf 39))
                      (fork (fork (leaf 39) (leaf 24)) (leaf 24)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 24) (leaf 39)) (leaf 19)) (leaf 19))
                    (leaf 19))
                  (leaf 19)))))))
      (leaf 4))
    (fork (fork (leaf 4) (leaf 0)) (leaf 0))

private def row35 : Tree :=
  fork
    (fork
      (fork
        (leaf 0)
        (fork
          (leaf 0)
          (fork
            (fork
              (leaf 0)
              (fork
                (fork (fork (leaf 0) (leaf 4)) (leaf 0))
                (fork
                  (fork
                    (leaf 0)
                    (fork (leaf 10) (fork (fork (leaf 10) (leaf 0)) (leaf 0))))
                  (fork
                    (fork (fork (fork (leaf 0) (leaf 10)) (leaf 10)) (leaf 0))
                    (leaf 0)))))
            (fork
              (fork
                (fork
                  (fork (fork (leaf 0) (leaf 10)) (leaf 0))
                  (fork (leaf 4) (fork (fork (leaf 4) (leaf 0)) (leaf 0))))
                (leaf 0))
              (leaf 0)))))
      (leaf 0))
    (leaf 0)

private def row36 : Tree :=
  leaf 0

private def row37 : Tree :=
  leaf 0

private def row38 : Tree :=
  leaf 0

private def row39 : Tree :=
  leaf 0

private def row40 : Tree :=
  leaf 0

private def row41 : Tree :=
  fork (leaf 0) (leaf 2)

private def row42 : Tree :=
  fork
    (leaf 0)
    (fork
      (leaf 2)
      (fork
        (fork
          (leaf 2)
          (fork
            (fork (fork (fork (leaf 10) (leaf 2)) (leaf 2)) (leaf 10))
            (fork
              (fork (leaf 10) (leaf 5))
              (fork (leaf 5) (fork (fork (leaf 5) (leaf 10)) (leaf 10))))))
        (fork
          (fork
            (fork (fork (fork (fork (leaf 10) (leaf 5)) (leaf 5)) (leaf 10)) (leaf 2))
            (leaf 2))
          (leaf 2))))

private def row43 : Tree :=
  fork
    (fork
      (fork
        (fork (leaf 0) (fork (leaf 0) (fork (fork (leaf 0) (leaf 5)) (leaf 5))))
        (leaf 0))
      (leaf 0))
    (fork
      (fork (leaf 7) (leaf 12))
      (fork
        (fork (leaf 12) (leaf 17))
        (fork
          (fork
            (leaf 17)
            (fork
              (fork
                (fork
                  (fork
                    (leaf 37)
                    (fork
                      (fork (fork (leaf 44) (leaf 58)) (leaf 44))
                      (fork (fork (leaf 44) (leaf 1024)) (leaf 1024))))
                  (leaf 34))
                (leaf 29))
              (fork
                (fork
                  (leaf 29)
                  (fork (fork (fork (leaf 27) (leaf 47)) (leaf 27)) (leaf 27)))
                (fork
                  (fork
                    (fork (leaf 27) (fork (fork (leaf 47) (leaf 32)) (leaf 32)))
                    (leaf 27))
                  (leaf 27)))))
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (leaf 27)
                    (fork (fork (fork (leaf 32) (leaf 47)) (leaf 27)) (leaf 27)))
                  (leaf 29))
                (fork
                  (leaf 34)
                  (fork
                    (fork (leaf 34) (leaf 41))
                    (fork
                      (fork (leaf 41) (leaf 1024))
                      (fork (fork (leaf 1024) (leaf 58)) (leaf 58))))))
              (leaf 22))
            (leaf 22)))))

private def row44 : Tree :=
  fork
    (leaf 0)
    (fork
      (leaf 0)
      (fork
        (leaf 0)
        (fork
          (fork
            (leaf 0)
            (fork
              (fork
                (fork
                  (fork (leaf 0) (leaf 12))
                  (fork
                    (fork (fork (fork (leaf 0) (leaf 18)) (leaf 0)) (leaf 0))
                    (leaf 0)))
                (leaf 0))
              (leaf 0)))
          (fork
            (fork
              (fork
                (leaf 0)
                (fork
                  (fork
                    (fork (leaf 0) (fork (fork (leaf 0) (leaf 18)) (leaf 18)))
                    (leaf 0))
                  (fork
                    (fork (leaf 0) (leaf 5))
                    (fork (fork (leaf 5) (leaf 12)) (leaf 12)))))
              (leaf 0))
            (leaf 0)))))

private def row45 : Tree :=
  leaf 0

private def row46 : Tree :=
  leaf 0

private def row47 : Tree :=
  leaf 0

private def row48 : Tree :=
  leaf 0

private def row49 : Tree :=
  leaf 0

private def row50 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork (fork (fork (leaf 18) (leaf 23)) (leaf 13)) (leaf 9))
                (leaf 9))
              (leaf 9))
            (fork
              (leaf 14)
              (fork
                (fork
                  (leaf 14)
                  (fork
                    (leaf 14)
                    (fork
                      (fork (leaf 14) (leaf 1051))
                      (fork (fork (leaf 1051) (leaf 16)) (leaf 16)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 16) (leaf 1051)) (leaf 14)) (leaf 14))
                    (fork (fork (fork (leaf 1051) (leaf 52)) (leaf 1051)) (leaf 1051)))
                  (fork
                    (fork (fork (leaf 1051) (leaf 52)) (leaf 14))
                    (fork (leaf 14) (fork (fork (leaf 14) (leaf 1051)) (leaf 1051))))))))
          (leaf 6))
        (leaf 0))
      (leaf 0))
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (leaf 29)
                    (fork
                      (fork (fork (leaf 46) (leaf 1024)) (leaf 41))
                      (fork (fork (leaf 41) (leaf 36)) (leaf 36))))
                  (leaf 24))
                (leaf 19))
              (fork
                (fork
                  (fork
                    (fork (leaf 14) (leaf 1051))
                    (fork (fork (fork (leaf 16) (leaf 1051)) (leaf 14)) (leaf 14)))
                  (leaf 14))
                (leaf 14)))
            (leaf 9))
          (fork
            (fork
              (fork
                (fork (leaf 9) (leaf 13))
                (fork (leaf 18) (fork (fork (leaf 18) (leaf 23)) (leaf 23))))
              (leaf 9))
            (leaf 9)))
        (fork
          (fork
            (fork
              (fork (leaf 22) (leaf 24))
              (fork
                (leaf 29)
                (fork
                  (fork (leaf 29) (leaf 36))
                  (fork
                    (fork (leaf 36) (fork (fork (leaf 51) (leaf 1024)) (leaf 1024)))
                    (fork
                      (fork (fork (leaf 1024) (leaf 51)) (leaf 39))
                      (fork (fork (leaf 39) (leaf 50)) (leaf 50)))))))
            (leaf 19))
          (fork
            (fork (leaf 19) (leaf 17))
            (fork
              (fork
                (leaf 17)
                (fork
                  (fork (fork (fork (leaf 17) (leaf 1051)) (leaf 1051)) (leaf 17))
                  (fork
                    (fork (leaf 17) (leaf 1051))
                    (fork (fork (leaf 1051) (leaf 17)) (leaf 17)))))
              (fork
                (fork
                  (fork
                    (fork (fork (leaf 17) (leaf 1051)) (leaf 17))
                    (fork
                      (fork (leaf 1051) (leaf 52))
                      (fork (fork (leaf 52) (leaf 1051)) (leaf 1051))))
                  (leaf 17))
                (leaf 17))))))
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork
                  (leaf 17)
                  (fork
                    (fork
                      (fork (fork (leaf 1051) (leaf 52)) (leaf 1051))
                      (fork (fork (leaf 1051) (leaf 17)) (leaf 17)))
                    (fork (fork (fork (leaf 17) (leaf 1051)) (leaf 17)) (leaf 17))))
                (leaf 17))
              (leaf 19))
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 50) (leaf 39)) (leaf 51)) (leaf 36))
                    (leaf 29))
                  (leaf 29))
                (fork
                  (fork
                    (fork
                      (fork (fork (leaf 52) (leaf 1024)) (leaf 47))
                      (fork (fork (leaf 65) (leaf 1024)) (leaf 1024)))
                    (fork
                      (fork (fork (leaf 46) (leaf 44)) (leaf 46))
                      (fork (fork (leaf 46) (leaf 1024)) (leaf 1024))))
                  (fork
                    (fork (fork (fork (leaf 1024) (leaf 46)) (leaf 44)) (leaf 37))
                    (fork (leaf 37) (fork (fork (leaf 37) (leaf 70)) (leaf 70))))))
              (fork
                (fork
                  (fork
                    (fork
                      (fork (fork (leaf 70) (leaf 37)) (leaf 37))
                      (fork (fork (leaf 44) (leaf 46)) (leaf 46)))
                    (fork (fork (fork (leaf 1024) (leaf 65)) (leaf 42)) (leaf 42)))
                  (leaf 32))
                (leaf 32))))
          (leaf 12))
        (fork
          (leaf 12)
          (fork
            (fork
              (leaf 12)
              (fork
                (fork (fork (fork (leaf 23) (leaf 18)) (leaf 18)) (leaf 23))
                (fork
                  (fork
                    (leaf 23)
                    (fork (fork (fork (leaf 48) (leaf 1026)) (leaf 33)) (leaf 33)))
                  (fork
                    (fork (fork (leaf 33) (leaf 1026)) (leaf 28))
                    (fork (fork (leaf 28) (leaf 23)) (leaf 23))))))
            (fork
              (fork
                (fork
                  (fork
                    (fork
                      (fork (leaf 23) (leaf 28))
                      (fork (fork (leaf 1026) (leaf 48)) (leaf 48)))
                    (leaf 23))
                  (leaf 18))
                (leaf 13))
              (fork
                (fork
                  (leaf 13)
                  (fork
                    (fork
                      (fork (fork (leaf 41) (leaf 12)) (leaf 12))
                      (fork (fork (leaf 41) (leaf 35)) (leaf 35)))
                    (fork
                      (fork (fork (leaf 35) (leaf 41)) (leaf 1051))
                      (fork (fork (leaf 1051) (leaf 41)) (leaf 41)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 41) (leaf 1051)) (leaf 41)) (leaf 12))
                    (leaf 12))
                  (fork
                    (fork (leaf 12) (fork (fork (leaf 12) (leaf 17)) (leaf 17)))
                    (fork (fork (fork (leaf 17) (leaf 12)) (leaf 12)) (leaf 12))))))))))

private def row51 : Tree :=
  leaf 0

private def row52 : Tree :=
  leaf 0

private def row53 : Tree :=
  fork
    (fork
      (fork
        (leaf 0)
        (fork
          (fork (fork (fork (leaf 8) (leaf 3)) (leaf 3)) (leaf 8))
          (fork (fork (leaf 8) (leaf 0)) (leaf 0))))
      (leaf 0))
    (leaf 0)

private def row54 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (leaf 0)
            (fork
              (leaf 0)
              (fork
                (fork
                  (leaf 0)
                  (fork
                    (fork (fork (fork (leaf 15) (leaf 8)) (leaf 8)) (leaf 15))
                    (leaf 15)))
                (fork
                  (fork (fork (leaf 15) (leaf 8)) (leaf 3))
                  (fork
                    (fork (leaf 3) (leaf 1))
                    (fork
                      (fork (leaf 1) (leaf 21))
                      (fork (fork (leaf 21) (leaf 3)) (leaf 3))))))))
          (leaf 0))
        (fork (leaf 0) (fork (fork (leaf 0) (leaf 3)) (leaf 3))))
      (leaf 0))
    (leaf 0)

private def row55 : Tree :=
  leaf 0

private def row56 : Tree :=
  leaf 0

private def row57 : Tree :=
  leaf 0

private def row58 : Tree :=
  leaf 0

private def row59 : Tree :=
  fork
    (fork
      (leaf 0)
      (fork
        (leaf 0)
        (fork
          (leaf 0)
          (fork
            (fork (leaf 0) (leaf 5))
            (fork
              (fork
                (leaf 5)
                (fork
                  (fork (fork (fork (leaf 15) (leaf 20)) (leaf 20)) (leaf 15))
                  (leaf 15)))
              (fork
                (fork (fork (leaf 15) (leaf 20)) (leaf 10))
                (fork (fork (leaf 10) (leaf 5)) (leaf 5))))))))
    (leaf 2)

private def row60 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork (fork (fork (leaf 21) (leaf 26)) (leaf 16)) (leaf 12))
              (leaf 12))
            (leaf 12))
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork
                      (fork (fork (leaf 1045) (leaf 17)) (leaf 17))
                      (fork (fork (leaf 55) (leaf 31)) (leaf 31)))
                    (leaf 17))
                  (leaf 17))
                (fork
                  (leaf 17)
                  (fork
                    (leaf 17)
                    (fork
                      (fork (leaf 17) (leaf 20))
                      (fork (fork (leaf 20) (leaf 17)) (leaf 17))))))
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 1045) (leaf 55)) (leaf 19)) (leaf 17))
                    (fork
                      (fork (leaf 1045) (leaf 19))
                      (fork (fork (leaf 19) (leaf 17)) (leaf 17))))
                  (fork
                    (fork
                      (fork (fork (leaf 55) (leaf 1045)) (leaf 1045))
                      (fork (fork (leaf 31) (leaf 55)) (leaf 55)))
                    (fork
                      (fork (fork (leaf 55) (leaf 31)) (leaf 1045))
                      (fork (fork (leaf 1045) (leaf 55)) (leaf 55)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 55) (leaf 1045)) (leaf 31)) (leaf 1045))
                    (leaf 17))
                  (fork
                    (leaf 17)
                    (fork
                      (fork (leaf 17) (leaf 44))
                      (fork (fork (leaf 44) (leaf 1045)) (leaf 1045)))))))
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 1045) (leaf 44)) (leaf 17)) (leaf 17))
                    (fork (leaf 1045) (fork (fork (leaf 1045) (leaf 55)) (leaf 55))))
                  (fork
                    (fork (fork (fork (leaf 17) (leaf 19)) (leaf 1045)) (leaf 17))
                    (leaf 17)))
                (leaf 17))
              (leaf 17))))
        (leaf 9))
      (leaf 2))
    (leaf 2)

private def row61 : Tree :=
  leaf 0

private def row62 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (leaf 22)
              (fork
                (leaf 29)
                (fork
                  (fork (leaf 29) (leaf 34))
                  (fork
                    (fork (leaf 34) (leaf 39))
                    (fork
                      (fork (leaf 39) (leaf 44))
                      (fork (fork (leaf 44) (leaf 1024)) (leaf 1024)))))))
            (leaf 17))
          (leaf 12))
        (fork
          (fork
            (fork
              (fork
                (leaf 7)
                (fork
                  (leaf 7)
                  (fork
                    (fork (leaf 7) (fork (fork (leaf 10) (leaf 7)) (leaf 7)))
                    (fork (fork (fork (leaf 7) (leaf 10)) (leaf 7)) (leaf 7)))))
              (leaf 7))
            (leaf 7))
          (fork
            (leaf 7)
            (fork
              (fork
                (leaf 7)
                (fork
                  (fork
                    (fork
                      (fork (leaf 9) (leaf 21))
                      (fork (fork (leaf 45) (leaf 28)) (leaf 28)))
                    (leaf 9))
                  (fork
                    (fork (leaf 9) (fork (fork (leaf 21) (leaf 1055)) (leaf 1055)))
                    (fork (fork (fork (leaf 1055) (leaf 21)) (leaf 9)) (leaf 9)))))
              (fork
                (fork
                  (fork
                    (fork (fork (leaf 9) (leaf 21)) (leaf 9))
                    (fork (fork (fork (leaf 28) (leaf 45)) (leaf 21)) (leaf 21)))
                  (leaf 7))
                (fork
                  (leaf 7)
                  (fork
                    (fork (leaf 7) (leaf 9))
                    (fork (fork (leaf 9) (leaf 1055)) (leaf 1055)))))))))
      (leaf 2))
    (fork
      (leaf 2)
      (fork
        (leaf 2)
        (fork
          (fork (leaf 2) (leaf 6))
          (fork (fork (leaf 6) (leaf 16)) (fork (fork (leaf 16) (leaf 11)) (leaf 11))))))

private def row63 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork (leaf 0) (fork (fork (fork (leaf 0) (leaf 5)) (leaf 0)) (leaf 0)))
              (leaf 0))
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 23) (leaf 16)) (leaf 11)) (leaf 29))
                    (leaf 16))
                  (fork
                    (fork (fork (fork (leaf 4) (leaf 1060)) (leaf 1060)) (leaf 4))
                    (leaf 4)))
                (fork
                  (fork (fork (fork (leaf 11) (leaf 16)) (leaf 23)) (leaf 11))
                  (fork
                    (fork (leaf 11) (leaf 9))
                    (fork
                      (fork (leaf 9) (leaf 29))
                      (fork (fork (leaf 29) (leaf 11)) (leaf 11))))))
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 11) (leaf 29)) (leaf 9)) (leaf 11))
                    (fork (leaf 23) (fork (fork (leaf 23) (leaf 16)) (leaf 16))))
                  (leaf 0))
                (leaf 0))))
          (leaf 1))
        (fork
          (fork
            (fork
              (fork (leaf 11) (leaf 16))
              (fork
                (leaf 21)
                (fork
                  (fork (leaf 21) (leaf 36))
                  (fork
                    (fork (leaf 36) (leaf 1035))
                    (fork
                      (fork (leaf 1035) (leaf 33))
                      (fork (fork (leaf 33) (leaf 1035)) (leaf 1035)))))))
            (leaf 11))
          (fork (fork (leaf 11) (leaf 6)) (leaf 6))))
      (leaf 0))
    (leaf 0)

private def row64 : Tree :=
  fork
    (fork
      (fork
        (leaf 0)
        (fork
          (fork
            (fork
              (leaf 0)
              (fork
                (fork
                  (fork
                    (fork (fork (leaf 11) (leaf 1065)) (leaf 4))
                    (fork
                      (fork (fork (leaf 1065) (leaf 11)) (leaf 1065))
                      (fork (fork (leaf 1065) (leaf 6)) (leaf 6))))
                  (fork
                    (leaf 11)
                    (fork
                      (fork (leaf 11) (leaf 1065))
                      (fork (fork (leaf 1065) (leaf 35)) (leaf 35)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 35) (leaf 1065)) (leaf 11)) (leaf 11))
                    (leaf 0))
                  (leaf 0))))
            (leaf 0))
          (fork
            (fork
              (leaf 0)
              (fork
                (leaf 0)
                (fork
                  (fork
                    (leaf 0)
                    (fork (fork (fork (leaf 1065) (leaf 11)) (leaf 1065)) (leaf 1065)))
                  (fork
                    (fork (fork (leaf 1065) (leaf 11)) (leaf 11))
                    (fork (fork (leaf 11) (leaf 0)) (leaf 0))))))
            (fork
              (fork
                (fork
                  (fork
                    (fork
                      (fork (leaf 0) (leaf 11))
                      (fork (fork (leaf 11) (leaf 1065)) (leaf 1065)))
                    (leaf 0))
                  (leaf 0))
                (fork
                  (fork
                    (fork (fork (fork (leaf 18) (leaf 11)) (leaf 11)) (leaf 11))
                    (fork (fork (leaf 18) (leaf 11)) (leaf 11)))
                  (fork
                    (fork (fork (leaf 11) (leaf 18)) (leaf 11))
                    (fork
                      (fork (leaf 11) (leaf 35))
                      (fork (fork (leaf 35) (leaf 18)) (leaf 18))))))
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 18) (leaf 35)) (leaf 11)) (leaf 18))
                    (leaf 11))
                  (fork
                    (fork (fork (fork (leaf 6) (leaf 18)) (leaf 1065)) (leaf 6))
                    (leaf 6)))
                (fork
                  (fork (fork (leaf 6) (leaf 1065)) (leaf 4))
                  (fork
                    (fork (leaf 4) (leaf 1065))
                    (fork (fork (leaf 1065) (leaf 11)) (leaf 11)))))))))
      (leaf 0))
    (leaf 2)

private def row65 : Tree :=
  fork (leaf 0) (leaf 2)

private def row66 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork (leaf 12) (leaf 13))
                (fork (leaf 18) (fork (fork (leaf 18) (leaf 23)) (leaf 23))))
              (leaf 12))
            (leaf 12))
          (fork
            (fork
              (fork
                (fork
                  (leaf 32)
                  (fork
                    (fork
                      (fork (fork (leaf 1024) (leaf 44)) (leaf 44))
                      (fork (fork (leaf 1024) (leaf 54)) (leaf 54)))
                    (fork (fork (fork (leaf 54) (leaf 1024)) (leaf 47)) (leaf 47))))
                (leaf 29))
              (leaf 24))
            (fork (fork (leaf 24) (leaf 22)) (leaf 22))))
        (leaf 9))
      (leaf 2))
    (leaf 2)

private def row67 : Tree :=
  leaf 0

private def row68 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork
                (leaf 19)
                (fork
                  (fork
                    (fork (fork (fork (leaf 24) (leaf 33)) (leaf 24)) (leaf 24))
                    (fork (leaf 24) (fork (fork (leaf 24) (leaf 33)) (leaf 33))))
                  (fork
                    (fork (fork (fork (leaf 33) (leaf 24)) (leaf 24)) (leaf 24))
                    (leaf 24))))
              (leaf 14))
            (leaf 9))
          (leaf 4))
        (leaf 0))
      (leaf 0))
    (fork
      (fork
        (fork
          (fork (leaf 12) (leaf 14))
          (fork
            (leaf 19)
            (fork
              (fork
                (leaf 19)
                (fork
                  (leaf 24)
                  (fork
                    (fork (leaf 24) (fork (fork (leaf 27) (leaf 24)) (leaf 24)))
                    (fork
                      (fork (fork (leaf 24) (leaf 27)) (leaf 1029))
                      (fork (fork (leaf 1029) (leaf 24)) (leaf 24))))))
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 24) (leaf 1029)) (leaf 27)) (leaf 24))
                    (leaf 24))
                  (leaf 29))
                (fork
                  (fork (leaf 29) (leaf 39))
                  (fork (fork (leaf 39) (leaf 34)) (leaf 34)))))))
        (leaf 9))
      (fork (fork (leaf 9) (leaf 7)) (leaf 7)))

private def row69 : Tree :=
  fork
    (leaf 0)
    (fork
      (fork
        (leaf 0)
        (fork
          (fork (fork (fork (leaf 8) (leaf 3)) (leaf 3)) (leaf 8))
          (fork
            (fork
              (leaf 8)
              (fork
                (fork (fork (fork (leaf 23) (leaf 18)) (leaf 18)) (leaf 23))
                (fork
                  (fork
                    (leaf 23)
                    (fork (fork (fork (leaf 1041) (leaf 33)) (leaf 1041)) (leaf 1041)))
                  (fork
                    (fork (fork (leaf 1041) (leaf 33)) (leaf 28))
                    (fork (fork (leaf 28) (leaf 23)) (leaf 23))))))
            (fork
              (fork
                (fork
                  (fork
                    (fork
                      (fork (leaf 23) (leaf 28))
                      (fork (fork (leaf 33) (leaf 1041)) (leaf 1041)))
                    (leaf 23))
                  (leaf 18))
                (leaf 13))
              (fork (fork (leaf 13) (leaf 8)) (leaf 8))))))
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork (leaf 8) (leaf 13))
                (fork (leaf 18) (fork (fork (leaf 18) (leaf 23)) (leaf 23))))
              (leaf 8))
            (leaf 3))
          (leaf 0))
        (leaf 0)))

private def row70 : Tree :=
  leaf 0

private def row71 : Tree :=
  leaf 0

private def row72 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork
                (leaf 7)
                (fork
                  (leaf 7)
                  (fork
                    (leaf 7)
                    (fork (leaf 7) (fork (fork (leaf 7) (leaf 13)) (leaf 13))))))
              (leaf 7))
            (fork
              (leaf 7)
              (fork
                (fork
                  (leaf 7)
                  (fork
                    (fork (fork (fork (leaf 19) (leaf 37)) (leaf 17)) (leaf 19))
                    (fork
                      (fork (leaf 19) (leaf 24))
                      (fork (fork (leaf 24) (leaf 31)) (leaf 31)))))
                (fork
                  (fork
                    (fork
                      (fork (fork (leaf 31) (leaf 24)) (leaf 19))
                      (fork (fork (leaf 17) (leaf 37)) (leaf 37)))
                    (leaf 24))
                  (fork
                    (fork (leaf 24) (leaf 12))
                    (fork (leaf 12) (fork (fork (leaf 12) (leaf 1049)) (leaf 1049))))))))
          (leaf 9))
        (fork
          (leaf 14)
          (fork
            (fork (leaf 14) (leaf 19))
            (fork
              (fork (leaf 19) (leaf 24))
              (fork
                (fork
                  (leaf 24)
                  (fork
                    (fork (fork (fork (leaf 1024) (leaf 44)) (leaf 44)) (leaf 1024))
                    (fork
                      (fork (leaf 1024) (leaf 41))
                      (fork (fork (leaf 41) (leaf 1024)) (leaf 1024)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 1024) (leaf 41)) (leaf 1024)) (leaf 44))
                    (leaf 29))
                  (leaf 29)))))))
      (leaf 2))
    (leaf 2)

private def row73 : Tree :=
  fork
    (fork (fork (fork (fork (leaf 9) (leaf 14)) (leaf 4)) (leaf 0)) (leaf 0))
    (leaf 0)

private def row74 : Tree :=
  fork
    (fork
      (leaf 0)
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 1059) (leaf 14)) (leaf 14)) (leaf 2))
                    (leaf 2))
                  (leaf 14))
                (fork
                  (fork
                    (fork (fork (fork (leaf 27) (leaf 7)) (leaf 7)) (leaf 7))
                    (fork (fork (leaf 27) (leaf 7)) (leaf 7)))
                  (fork (fork (fork (leaf 7) (leaf 27)) (leaf 9)) (leaf 9))))
              (leaf 0))
            (leaf 0))
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 14) (leaf 38)) (leaf 21)) (leaf 14))
                    (leaf 14))
                  (leaf 2))
                (fork
                  (fork
                    (fork (leaf 14) (fork (fork (leaf 21) (leaf 1059)) (leaf 1059)))
                    (leaf 14))
                  (fork (fork (leaf 14) (leaf 2)) (leaf 2))))
              (fork
                (fork
                  (fork
                    (leaf 14)
                    (fork (leaf 14) (fork (fork (leaf 14) (leaf 38)) (leaf 38))))
                  (leaf 14))
                (leaf 14)))
            (fork
              (fork
                (fork
                  (leaf 14)
                  (fork
                    (fork (fork (fork (leaf 38) (leaf 14)) (leaf 14)) (leaf 38))
                    (fork
                      (fork (leaf 38) (leaf 21))
                      (fork (fork (leaf 21) (leaf 14)) (leaf 14)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 1059) (leaf 21)) (leaf 9)) (leaf 9))
                    (fork (fork (leaf 1059) (leaf 21)) (leaf 21)))
                  (fork
                    (fork (fork (leaf 21) (leaf 1059)) (leaf 14))
                    (fork (leaf 14) (fork (fork (leaf 14) (leaf 1059)) (leaf 1059))))))
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 1059) (leaf 14)) (leaf 14)) (leaf 1059))
                    (leaf 9))
                  (leaf 7))
                (fork
                  (fork
                    (leaf 7)
                    (fork (fork (fork (leaf 1059) (leaf 21)) (leaf 1059)) (leaf 1059)))
                  (fork (fork (fork (leaf 1059) (leaf 21)) (leaf 14)) (leaf 14)))))))
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (leaf 14) (fork (fork (leaf 21) (leaf 1059)) (leaf 1059)))
                    (leaf 7))
                  (fork
                    (leaf 9)
                    (fork
                      (fork (leaf 9) (leaf 21))
                      (fork (fork (leaf 21) (leaf 1059)) (leaf 1059)))))
                (fork
                  (fork
                    (fork (fork (fork (leaf 14) (leaf 21)) (leaf 38)) (leaf 14))
                    (fork (leaf 14) (fork (fork (leaf 14) (leaf 21)) (leaf 21))))
                  (fork
                    (fork (fork (fork (leaf 21) (leaf 14)) (leaf 14)) (leaf 14))
                    (leaf 14))))
              (fork
                (fork
                  (fork
                    (fork (leaf 2) (leaf 14))
                    (fork
                      (fork (fork (leaf 1059) (leaf 21)) (leaf 1059))
                      (fork (fork (leaf 1059) (leaf 14)) (leaf 14))))
                  (leaf 2))
                (leaf 2)))
            (leaf 0))
          (fork
            (leaf 0)
            (fork
              (fork (leaf 0) (leaf 2))
              (fork
                (fork
                  (leaf 2)
                  (fork
                    (fork (fork (fork (leaf 14) (leaf 38)) (leaf 1059)) (leaf 14))
                    (leaf 14)))
                (fork
                  (fork (fork (leaf 14) (leaf 1059)) (leaf 7))
                  (fork
                    (fork (leaf 7) (leaf 9))
                    (fork
                      (fork (leaf 9) (leaf 1059))
                      (fork (fork (leaf 1059) (leaf 14)) (leaf 14)))))))))))
    (fork
      (fork
        (fork
          (fork
            (fork
              (fork
                (fork
                  (fork
                    (fork (fork (fork (leaf 14) (leaf 1059)) (leaf 9)) (leaf 7))
                    (fork
                      (fork (leaf 1059) (leaf 38))
                      (fork (fork (leaf 38) (leaf 14)) (leaf 14))))
                  (leaf 2))
                (leaf 0))
              (leaf 0))
            (fork
              (fork
                (fork
                  (leaf 2)
                  (fork
                    (fork (fork (fork (leaf 14) (leaf 1059)) (leaf 21)) (leaf 14))
                    (leaf 14)))
                (leaf 2))
              (fork
                (fork (leaf 2) (leaf 14))
                (fork
                  (leaf 14)
                  (fork
                    (fork (leaf 14) (leaf 21))
                    (fork
                      (fork (leaf 21) (leaf 38))
                      (fork (fork (leaf 38) (leaf 14)) (leaf 14))))))))
          (leaf 0))
        (leaf 0))
      (fork
        (fork
          (leaf 0)
          (fork
            (fork
              (fork
                (fork
                  (fork (fork (fork (leaf 0) (leaf 3)) (leaf 0)) (leaf 0))
                  (leaf 0))
                (leaf 0))
              (fork (fork (fork (fork (leaf 0) (leaf 3)) (leaf 0)) (leaf 0)) (leaf 0)))
            (fork
              (fork
                (fork
                  (leaf 0)
                  (fork
                    (leaf 0)
                    (fork (leaf 0) (fork (fork (leaf 0) (leaf 3)) (leaf 3)))))
                (leaf 0))
              (leaf 0))))
        (fork
          (fork
            (fork
              (fork
                (leaf 0)
                (fork
                  (fork
                    (fork (fork (fork (leaf 3) (leaf 0)) (leaf 0)) (leaf 0))
                    (leaf 3))
                  (fork (fork (leaf 3) (leaf 0)) (leaf 0))))
              (leaf 0))
            (leaf 0))
          (leaf 0))))

private def row75 : Tree :=
  leaf 0

private def row76 : Tree :=
  leaf 0

private def row77 : Tree :=
  leaf 0

private def row78 : Tree :=
  fork
    (fork
      (fork
        (fork
          (fork
            (fork
              (leaf 22)
              (fork
                (fork
                  (fork
                    (leaf 27)
                    (fork
                      (fork (fork (leaf 30) (leaf 27)) (leaf 30))
                      (fork (fork (leaf 30) (leaf 1024)) (leaf 1024))))
                  (leaf 27))
                (fork
                  (fork (leaf 27) (fork (fork (leaf 36) (leaf 27)) (leaf 27)))
                  (fork (fork (fork (leaf 27) (leaf 36)) (leaf 27)) (leaf 27)))))
            (leaf 17))
          (leaf 12))
        (leaf 7))
      (leaf 2))
    (leaf 2)

private def row79 : Tree :=
  fork
    (fork
      (fork
        (fork (leaf 0) (leaf 1))
        (fork
          (fork
            (fork
              (fork (leaf 11) (leaf 16))
              (fork
                (fork
                  (fork
                    (fork (leaf 26) (leaf 31))
                    (fork (leaf 1035) (fork (fork (leaf 1035) (leaf 36)) (leaf 36))))
                  (leaf 26))
                (fork (fork (leaf 26) (leaf 21)) (leaf 21))))
            (leaf 11))
          (fork (fork (leaf 11) (leaf 6)) (leaf 6))))
      (leaf 0))
    (leaf 0)

def ledger (p : Nat) : Tree :=
  if p<40 then
    if p<20 then
      if p<10 then
        if p<5 then
          if p<2 then
            if p<1 then row0 else row1
          else
            if p<3 then row2 else if p<4 then row3 else row4
        else
          if p<7 then
            if p<6 then row5 else row6
          else
            if p<8 then row7 else if p<9 then row8 else row9
      else
        if p<15 then
          if p<12 then
            if p<11 then row10 else row11
          else
            if p<13 then row12 else if p<14 then row13 else row14
        else
          if p<17 then
            if p<16 then row15 else row16
          else
            if p<18 then row17 else if p<19 then row18 else row19
    else
      if p<30 then
        if p<25 then
          if p<22 then
            if p<21 then row20 else row21
          else
            if p<23 then row22 else if p<24 then row23 else row24
        else
          if p<27 then
            if p<26 then row25 else row26
          else
            if p<28 then row27 else if p<29 then row28 else row29
      else
        if p<35 then
          if p<32 then
            if p<31 then row30 else row31
          else
            if p<33 then row32 else if p<34 then row33 else row34
        else
          if p<37 then
            if p<36 then row35 else row36
          else
            if p<38 then row37 else if p<39 then row38 else row39
  else
    if p<60 then
      if p<50 then
        if p<45 then
          if p<42 then
            if p<41 then row40 else row41
          else
            if p<43 then row42 else if p<44 then row43 else row44
        else
          if p<47 then
            if p<46 then row45 else row46
          else
            if p<48 then row47 else if p<49 then row48 else row49
      else
        if p<55 then
          if p<52 then
            if p<51 then row50 else row51
          else
            if p<53 then row52 else if p<54 then row53 else row54
        else
          if p<57 then
            if p<56 then row55 else row56
          else
            if p<58 then row57 else if p<59 then row58 else row59
    else
      if p<70 then
        if p<65 then
          if p<62 then
            if p<61 then row60 else row61
          else
            if p<63 then row62 else if p<64 then row63 else row64
        else
          if p<67 then
            if p<66 then row65 else row66
          else
            if p<68 then row67 else if p<69 then row68 else row69
      else
        if p<75 then
          if p<72 then
            if p<71 then row70 else row71
          else
            if p<73 then row72 else if p<74 then row73 else row74
        else
          if p<77 then
            if p<76 then row75 else row76
          else
            if p<78 then row77 else if p<79 then row78 else row79

set_option maxHeartbeats 12000000 in
theorem checked : ∀p : Fin 80,passed ledger p.val=true := by decide +kernel

end Rule30.Coupler.Beat.Wake
