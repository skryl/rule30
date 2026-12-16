import Rule30.PentaMirrorBrakePeriod
import Rule30.PentaMirrorMeet

/-! Each fixed stop stores two 29-bit references. Comparing them
to the current 29-cell window gives the arrival and departure gates.
The phase references use a bounded evaluator on installation data. -/
namespace Rule30.Penta.Mirror.Brake
set_option Elab.async false
set_option maxRecDepth 8192


abbrev Face := Fin 29 → Bool

instance : DecidableEq Face := fun a b => decidable_of_iff (∀j,a j=b j) ⟨funext,congrFun⟩

def read (z : Row) (i : Nat) : Face := fun j => z ((i:Int)-14+j.val)

def face (i t : Nat) : Face := fun j =>
  let q := (t%78474)/2706
  let r := (t%78474)%2706
  let a := ((i:Int)-14+j.val+18*q)%29
  (Packet.evolve window r).testBit (2784-r+a.toNat)

theorem actual (i t : Nat) : face i t=read (run seed t) i := by
  funext j
  let q := (t%78474)/2706
  let r := (t%78474)%2706
  let a := ((i:Int)-14+j.val+18*q)%29
  change (Packet.evolve window r).testBit (2784-r+a.toNat)=run seed t ((i:Int)-14+j.val)
  rw [←remainder period t,show t%78474=2706*q+r by omega,spinning,
    residue r (show ((i:Int)-14+j.val+18*q)%29=↑a.toNat%29 by unfold a;omega),
    short _ (by omega) _ (by unfold a;omega)]

theorem visible (i u v : Nat) (e : read (run seed u) i=read (run seed v) i) :
    run seed u=run seed v := by
  funext j
  let a := (j-((i:Int)-14))%29
  have h : j%29=((i:Int)-14+↑a.toNat)%29 := by unfold a;omega
  rw [residue u h,residue v h]
  exact congrFun e ⟨a.toNat,by unfold a;omega⟩

theorem equal (i u v : Nat) (a : u<v+78474) (b : v<u+78474) :
    read (run seed u) i=face i v ↔ u=v := by
  rw [actual]
  constructor
  · intro e
    have r := visible _ _ _ e
    rcases Nat.lt_trichotomy u v with h|h|h
    · exact (distinct h b r).elim
    · exact h
    exact (distinct h a r.symm).elim
  rintro rfl;rfl

inductive Panel where
  | free
  | stop (c : Color) (entry exit : Face)

def gate (p : Panel) (w : Face) :=
  match p with
  | .free => Color.go
  | .stop c a b => if w=a then c else if w=b then Color.go else Color.wait

def stop (c : Color) (i t l : Nat) := Panel.stop c (face i t) (face i (t+l))

theorem timing (c : Color) (i t l r : Nat) (n : 0<l) (b : l<78474) (h : r≤l) :
    gate (stop c i t l) (read (run seed (t+r)) i)=
      if r=0 then c else if r=l then Color.go else Color.wait := by
  simp [stop,gate,equal i (t+r) t (by omega) (by omega),
    equal i (t+r) (t+l) (by omega) (by omega)]

theorem sameFace {i j t u : Nat} (e : i%29=j%29) (f : t%78474=u%78474) :
    face i t=face j u := by
  funext a
  simp only [face,f]
  congr 3
  omega

end Rule30.Penta.Mirror.Brake
