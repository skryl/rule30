import Rule30.RescanProof
import Rule30.RescanTable

/-!
Every binary trace of length eight occurs among inputs to the same
rescan controller. Thirteen data sites suffice. The reports theorem
covers all 2984 physical ticks, including the intervals between reads.
-/
namespace Rule30.Sensor.Rescan

open ReturnMemory

def compile (u : Fin 256) : List Bool := payload (data u.val) 13
def row (u : Fin 256) := seed false (compile u)

theorem literal (u : Fin 256) : (compile u).length=13 := by
  simp [compile,payload]

theorem bound (u : Fin 256) (i : Int) (hi : 17<i) : row u i=false := by
  rw [row,seed,if_neg (by omega),if_neg (by omega),
    List.getElem?_eq_none (by rw [literal];omega)]
  rfl

theorem samples (u : Fin 256) (n : Nat) (hn : n<8) :
    reading (row u) n=u.val.testBit n := by
  have h := verified (u.val/16) (by omega) ⟨n,hn⟩ ⟨u.val%16,by omega⟩
  have p : Packed (row u) 1 (packed u.val) := loaded false _ 13 (bounded _)
  rw [row,(prepared _ _).evaluate p n]
  change (test ((batch (u.val/16) n >>> (3072*(u.val%16)))%128) ==
    (16*(u.val/16)+u.val%16).testBit n)=true at h
  rw [exactInput _ _ _ (by omega) hn,show 16*(u.val/16)+u.val%16=u.val by omega] at h
  exact eq_of_beq h

theorem reports (u : Fin 256) (t : Nat) (ht : t<2984) :
    (alarm false).fires (run (row u) t) ↔
      ∃ n, t=373*n+6 ∧ u.val.testBit n=true := by
  have h : Ready (row u) false false := prepared _ _
  rw [h.reports]
  exact exists_congr fun n => and_congr_right fun p => by rw [samples u n (by omega)]

theorem paths (u : Fin 256) (n : Nat) (hn : n<8) :
    let y := run (row u) (373*n+36)
    (In y (-19) true ↔ u.val.testBit n=true) ∧
    (Out y (-11) false ↔ u.val.testBit n=false) := by
  have h : Ready (row u) false false := prepared _ _
  rw [←samples u n hn]
  exact ⟨(h.paths n).1,(h.paths n).2.1⟩

theorem prescribed (s : Fin 8 → Bool) :
    ∃ u : Fin 256, ∀ n : Fin 8, reading (row u) n.val=s n := by
  let v : Nat := (s 0).toNat+2*(s 1).toNat+4*(s 2).toNat+8*(s 3).toNat+
    16*(s 4).toNat+32*(s 5).toNat+64*(s 6).toNat+128*(s 7).toNat
  have e : ∀ a b c d f g h j : Bool,
      let y := a.toNat+2*b.toNat+4*c.toNat+8*d.toNat+
        16*f.toNat+32*g.toNat+64*h.toNat+128*j.toNat
      y<256 ∧ y.testBit 0=a ∧ y.testBit 1=b ∧ y.testBit 2=c ∧ y.testBit 3=d ∧
        y.testBit 4=f ∧ y.testBit 5=g ∧ y.testBit 6=h ∧ y.testBit 7=j := by decide +kernel
  obtain ⟨p,t0,t1,t2,t3,t4,t5,t6,t7⟩ := e (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
  refine ⟨⟨v,p⟩,?_⟩
  rintro ⟨n,hn⟩
  rw [samples _ _ hn]
  match n with
  | 0 => exact t0
  | 1 => exact t1
  | 2 => exact t2
  | 3 => exact t3
  | 4 => exact t4
  | 5 => exact t5
  | 6 => exact t6
  | 7 => exact t7
  | _+8 => omega

end Rule30.Sensor.Rescan
