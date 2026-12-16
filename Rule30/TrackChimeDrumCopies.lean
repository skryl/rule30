import Rule30.TrackChimeDrumResult

/-! The existing wait contains 128 chances to read a complete triple.
A scheduled opportunity needs only the same two-head-transfer sample
spacing. No extra time or movement is requested. -/
namespace Rule30.TrackChime.Drum
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 300000

variable (p : CTS.Program) (w : Word) (i : Nat)

/-- For copy r, the three samples occur after 14+4r, 16+4r and
18+4r head transfers. Consecutive copies share their endpoint. -/
def retry (d : Device p) (r : Fin 128) : Reply :=
  let a := repeatDelay (14+4*r.val) d.q (arm d.world)
  let b := repeatDelay 2 a.1 a.2
  let f := repeatDelay 2 b.1 b.2
  ⟨bit a.2,bit b.2,f.1,f.2⟩

theorem original (d : Device p) : retry p d 0=observe p d := rfl

theorem room (r : Fin 128) :
    Ray.launchAt p w once i+((14+4*r.val)*Cone.half p w i+4*Cone.half p w i)<
      Ray.launchAt p w once (i+1) := by
  have f := upcoming p w i
  dsimp only at f
  have q := Cone.large p w i
  have a := Nat.mul_le_mul_right (Cone.half p w i)
    (show 14+4*r.val≤522 by omega)
  have h (b : Option Bool) : 511≤work b+1 := by
    cases b with
    | none => decide
    | some v => cases v <;> decide
  have z := Nat.mul_le_mul_right (Cone.half p w i) (h (line p w i).head?)
  omega

theorem captured (r : Fin 128) :
    (retry p (cycle p (start p w) i) r).answer=(line p w i).head? := by
  rw [running]
  simp only [retry,Reply.answer,total,plus,ideal]
  have f := Nat.mul_le_mul_right (Cone.half p w i) (show 14≤14+4*r.val by omega)
  rw [actual _ _ _ _ (by omega),actual _ _ _ _ (by omega),actual _ _ _ _ (by omega)]
  let q := Cone.half p w i
  let t := Ray.launchAt p w once i
  let n := (14+4*r.val)*q
  have b : t+(n+2*q)=t+n+2*q := by omega
  have d : t+(n+2*q+2*q)=t+n+4*q := by omega
  unfold n t q at b d
  rw [b,d,Ray.clear]

theorem audible (r : Fin 128) :
    let a := retry p (cycle p (start p w) i) r
    a.first≠bit a.world ↔ line p w i=[] := by
  dsimp only
  rw [change,captured]
  cases line p w i <;> simp

theorem sufficient (r : Fin 128) :
    (retry p (cycle p (start p w) i) r).answer=(result p w i).answer := by
  rw [captured,head]

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem anyCopy (choice : Nat → Fin 128) :
    (∃j,let u := Penta.Fixed.input q s
        let a := retry Penta.Fixed.source (cycle Penta.Fixed.source (start Penta.Fixed.source u) j)
          (choice j)
        a.first≠bit a.world) ↔ Halts (Two.step q) (Two.stopped q) s := by
  apply Iff.trans _ (Penta.Fixed.correct q s)
  exact exists_congr fun j => audible Penta.Fixed.source (Penta.Fixed.input q s) j (choice j)

end Rule30.TrackChime.Drum
