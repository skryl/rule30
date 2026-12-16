import Rule30.ForwardLoomB75QuartetInput

namespace Rule30.ForwardLoom.B75.Quartet
open Rule30.HiddenTile
open Rule30.HiddenTile.Holly
open Rule30.HiddenTile.Holly.Home.Nine
open Rule30.Recurrent (frame)
open Rule30.HiddenTile.Fir (view)
open Rule30.Routing.Op (LeftEq)
set_option Elab.async false

def recent (u : Wire) (t a : Nat) :=
  u a ∧ a<t ∧ ∀s,a<s → s<t → ¬u s
def recentWith (u : Wire) (t : Nat) (f : Nat → Prop) :=
  ∃a,recent u t a ∧ f a
def one (u : Wire) (t : Nat) :=
  recentWith u t fun a => a%35=26 ∨ a%35=6
def two (u : Wire) (t : Nat) :=
  recentWith u t fun b => b%35=23 ∧ one u b
def three (u : Wire) (t : Nat) :=
  recentWith u t fun c => c%35=26 ∧ two u c
def full (u : Wire) (t : Nat) := u t ∧ t%35=23 ∧ three u t

variable {u : Wire} {k s : Nat}

theorem absent (h : Grid u) (l : 524288*k<s) (a : s<524288*(k+1)) : ¬u s := by
  intro e
  obtain ⟨n,z⟩ := h _ e
  omega

theorem update (h : Grid u) (k : Nat) (f : Nat → Prop) :
    recentWith u (524288*(k+1)) f ↔
      if tap u (524288*k) then f (524288*k) else recentWith u (524288*k) f := by
  split
  · rename_i e
    have y := (tapped ..).mp e
    constructor
    · rintro ⟨a,⟨c,l,z⟩,w⟩
      have r : a=524288*k := by
        rcases Nat.lt_trichotomy a (524288*k) with q|q|q
        · exact False.elim (z _ q (by omega) y)
        · exact q
        exact False.elim (absent h q l c)
      rwa [←r]
    exact fun a => ⟨_,⟨y,by omega,fun _ l q => absent h l q⟩,a⟩
  rename_i e
  have y : ¬u (524288*k) := fun a => e ((tapped ..).mpr a)
  constructor
  · rintro ⟨a,⟨c,l,z⟩,w⟩
    have r : a<524288*k := by
      rcases Nat.lt_trichotomy a (524288*k) with q|q|q
      · exact q
      · exact False.elim (y (q ▸ c))
      exact False.elim (absent h q l c)
    exact ⟨a,⟨c,r,fun t a b => z t a (by omega)⟩,w⟩
  rintro ⟨a,⟨c,l,z⟩,w⟩
  refine ⟨a,⟨c,by omega,?_⟩,w⟩
  intro t a b
  rcases Nat.lt_trichotomy t (524288*k) with q|rfl|q
  · exact z t a q
  · exact y
  exact absent h q b

theorem progress (v : Mode) (m : Label) (b : Bool) :
    ((next v m b=1 ∨ next v m b=3) ↔ if b then v=2 ∨ v=1 else m=1 ∨ m=3) ∧
    (next v m b=2 ↔ if b then v=3 ∧ (m=1 ∨ m=3) else m=2) ∧
    (next v m b=3 ↔ if b then v=2 ∧ m=2 else m=3) := by
  decide +revert +kernel

theorem modes (t : Nat) :
    (mode t=3 ↔ t%35=23) ∧ (mode t=2 ↔ t%35=26) ∧ (mode t=1 ↔ t%35=6) := by
  have e : ∀q : Fin 35,
      let v : Mode := if q.val=23 then 3 else if q.val=26 then 2 else if q.val=6 then 1 else 0
      (v=3 ↔ q.val=23) ∧ (v=2 ↔ q.val=26) ∧ (v=1 ↔ q.val=6) := by decide +kernel
  exact e ⟨t%35,Nat.mod_lt _ (by decide)⟩

theorem history (h : Grid u) (k : Nat) :
    ((state u k=1 ∨ state u k=3) ↔ one u (524288*k)) ∧
    (state u k=2 ↔ two u (524288*k)) ∧
    (state u k=3 ↔ three u (524288*k)) := by
  induction k with
  | zero =>
    simp [state,one,two,three,recentWith,recent]
  | succ k ih =>
    obtain ⟨a,b,c⟩ := progress (timer k) (state u k) (tap u (524288*k))
    obtain ⟨p,q,r⟩ := modes (524288*k)
    change (timer k=3 ↔ _) at p
    change (timer k=2 ↔ _) at q
    change (timer k=1 ↔ _) at r
    rw [state,a,b,c]
    refine ⟨?_,?_,?_⟩
    · rw [one,update h]
      simp only [q,r,ih.1]
      rfl
    · rw [two,update h]
      simp only [p,ih.1,ih.2.1]
      rfl
    rw [three,update h]
    simp only [q,ih.2.1,ih.2.2]
    rfl

theorem exactReport (h : Grid u) (k : Nat) :
    reports u k ↔ full u (524288*k) := by
  rw [reports,report,timer,(modes _).1,(history h k).2.2,tapped,full]
  exact ⟨fun ⟨a,b,c⟩ => ⟨c,a,b⟩,fun ⟨c,a,b⟩ => ⟨a,b,c⟩⟩

end Rule30.ForwardLoom.B75.Quartet
