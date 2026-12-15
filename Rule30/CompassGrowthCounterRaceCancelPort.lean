import Rule30.CompassGrowthCounterRaceCancel

/-!
Two raw pins on a common reference row. Put the X bit at 6
and the Y bit at 13. Within 34 ticks the stationary detector
sees their exclusive OR. The 11 case protects all future ticks
if the periodic half-line is present on the left.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (lit)
open Stop (detector)

def packed (p q : Bool) : Nat :=
  if p then (if q then 0xf2f9e46d6f2d2107d else 0xf2f9c46d6f2d2107d)
  else (if q then 0xf2f9e42d6f2d2107d else 0xf2f9c42d6f2d2107d)

def cone (p q : Bool) (j : Int) := (packed p q).testBit (j+36).toNat

private theorem packedAt (p q : Bool) (i : Fin 72) :
    (packed p q).testBit i.val=port p q (↑i.val-36) := by
  cases p <;> cases q <;> decide +revert +kernel

def pins (z : Row) (p q : Bool) := ∀ j,-36≤j → j≤35 → z j=port p q j
def seen (p q : Bool) (t : Nat) :=
  let s := Four.sweep 1 (packed p q) t
  s.testBit (34-t)=false ∧ s.testBit (35-t)=false ∧
    s.testBit (36-t)=true ∧ s.testBit (37-t)=true
def hits (p q : Bool) (t : Nat) :=
  (p=true ∧ q=false ∧ t=34) ∨ (p=false ∧ q=true ∧ (t=23 ∨ t=26 ∨ t=29 ∨ t=33))

private theorem check (p q : Bool) (t : Fin 35) : seen p q t.val ↔ hits p q t.val := by
  unfold seen hits
  cases p <;> cases q <;> decide +revert +kernel

variable {z : Row} {p q : Bool} {t : Nat}

theorem pins.table (h : pins z p q) (l : t≤34) :
    lit (run z t) ↔ hits p q t := by
  have f : Switch.Strip (cone p q) (-36) (packed p q) := by
    intro i
    rw [cone,show ((-36:Int)+↑i+36).toNat=i by omega]
  have m (j : Int) (a : -2≤j) (b : j≤1) :
      run z t j=(Four.sweep 1 (packed p q) t).testBit ((j+36).toNat-t) := by
    have e : run z t j=run (cone p q) t j := by
      apply light_cone
      intro k b d
      have c := packedAt p q ⟨(k+36).toNat,by omega⟩
      dsimp only at c
      rw [show (↑(k+36).toNat:Int)-36=k by omega] at c
      rw [h k (by omega) (by omega),cone,c]
    rw [e,←f.after t,Ruler.frame]
    congr 1
    omega
  rw [lit,m _ (by decide) (by decide),m _ (by decide) (by decide),
    m _ (by decide) (by decide),m _ (by decide) (by decide)]
  exact check p q ⟨t,by omega⟩

theorem pins.xor (h : pins z p q) :
    (∃ t≤34,detector.fires (run z t)) ↔ p≠q := by
  constructor
  · rintro ⟨t,l,f⟩ e
    have u := (h.table l).mp ((Stop.fires _).mp f)
    rcases u with ⟨a,b,_⟩|⟨a,b,_⟩ <;> rw [e,b] at a <;> contradiction
  intro g
  cases p <;> cases q <;> first | contradiction | skip
  · exact ⟨23,by decide,(Stop.fires _).mpr ((h.table (by decide)).mpr (by unfold hits;decide))⟩
  exact ⟨34,by decide,(Stop.fires _).mpr ((h.table (by decide)).mpr (by unfold hits;decide))⟩

theorem leftOnly (h : pins z true false) : Queue.Flare.first z 34 := by
  refine ⟨(h.table (by decide)).mpr (by unfold hits;decide),?_⟩
  intro t l
  rw [h.table (by omega),hits]
  simp [show t≠34 by omega]

theorem rightOnly (h : pins z false true) : Queue.Flare.first z 23 := by
  refine ⟨(h.table (by decide)).mpr (by unfold hits;decide),?_⟩
  intro t l
  rw [h.table (by omega),hits]
  simp;omega

theorem receiver {z : Row} (h : pins z p q) (a b : Bool) :
    let f := Growth.replace (Growth.replace z 6 a) 13 b
    (∃ t≤34,detector.fires (run f t)) ↔ a≠b := by
  apply pins.xor (p:=a) (q:=b)
  intro j l u
  rw [Growth.replace,Growth.replace,h j l u,port,port]
  split <;> split <;> simp_all <;> omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
