import Rule30.HiddenTileRailPacket

/-! Launch a program with an arbitrary single-site initial carry.
All earlier installation of the program is independent of it. -/
namespace Rule30.HiddenTile.Rail
open Buffer (Command Signal tone duration applyAll)
open Ruler (frame)

def source (rs : List Command) : Row := fun i =>
  if i<port rs-48 then Restart.under (tone false) (port rs) 48 (chain rs) i else
  if i<port rs+17 then (Buffer.word false).testBit (i-(port rs-48)).toNat else
  blank.testBit (i-(port rs+17)).toNat

def launch (rs : List Command) (b : Bool) :=
  if b then source rs else Register.set (source rs) (port rs+22) false

def amount (rs : List Command) := 48+duration rs.length

theorem arm (rs : List Command) :
    Buffer.Loaded (source rs) (port rs+17) false ⟨1,by decide⟩ := by
  constructor
  · intro i hi
    rw [source,if_neg (by omega),if_pos (by omega),
      show (port rs+17-65+↑i-(port rs-48)).toNat=i by omega]
  refine ⟨3,by decide,?_⟩
  rw [show (Buffer.source ⟨1,by decide⟩).value 3=blank by decide +kernel]
  intro i _
  rw [source,if_neg (by omega),if_neg (by omega),
    show (port rs+17+↑i-(port rs+17)).toNat=i by omega]

theorem single (rs : List Command) (i : Int) :
    launch rs false i≠launch rs true i ↔ i=port rs+22 := by
  have h : source rs (port rs+22)=true := by
    rw [show port rs+22=port rs+17+5 by omega]
    exact (arm rs).contact
  by_cases e : i=port rs+22
  · simp [launch,Register.set,e,h]
  simp [launch,Register.set,e]

theorem starts (rs : List Command) (b : Bool) :
    (∀ t, t<48 → Strip (frame (launch rs b) t) (port rs-48) 2 (tone false t)) ∧
    Signal (frame (launch rs b) 48) (port rs-48) b := by
  rw [show port rs-48=port rs+17-65 by omega]
  cases b
  · have h := (arm rs).clear
    rw [show port rs+17+5=port rs+22 by omega] at h
    exact h
  exact ⟨fun _ h => (arm rs).pair (by unfold Buffer.finish;omega),(arm rs).out⟩

theorem program (rs : List Command) (b : Bool) :
    Loaded (run (launch rs b) 48) b rs := by
  obtain ⟨f,g⟩ := starts rs b
  have h := Buffer.position g
  rw [show port rs-48+↑(48:Nat)=port rs by omega] at h
  refine ⟨h,?_⟩
  apply Restart.realized (d:=48) (t:=0) (c:=tone false)
  · intro i hi
    rw [run,launch]
    split
    · rw [source,if_pos (by omega)]
    rw [Register.set,if_neg (by omega),source,if_pos (by omega)]
  intro t ht
  rw [Nat.zero_add,Int.natCast_zero,Int.sub_zero]
  exact f t ht

theorem finish (rs : List Command) (b : Bool) :
    Loaded (run (launch rs b) (amount rs)) (applyAll b rs) [] := by
  rw [amount,run_add]
  exact (program rs b).endState

theorem silent (rs : List Command) (b : Bool) (i : Int) (h : port rs+57≤i) :
    launch rs b i=false := by
  have f : blank.testBit (i-(port rs+17)).toNat=false :=
    Nat.testBit_lt_two_pow (by
      have z : 2^40≤2^(i-(port rs+17)).toNat := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.lt_of_lt_of_le (by decide) z)
  cases b <;> simp [launch,Register.set,source,show i≠port rs+22 by omega,
    show ¬i<port rs-48 by omega,show ¬i<port rs+17 by omega,f]

end Rule30.HiddenTile.Rail
