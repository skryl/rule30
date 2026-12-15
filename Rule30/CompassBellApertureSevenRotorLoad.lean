import Rule30.CompassBellApertureSevenRotor

namespace Rule30.Watched.Control.Seven.Edge.Rotor
open FeedRail

def Loaded (s : Row) (r : Nat) :=
  ∃ x,Onward x ∧ ∀ i : Int,i≤15*r+38 → s i=row (train r x) i

variable {s : Row} {r d : Nat}

theorem loaded (h : Crossing s d r) : Loaded (run s d) r := h.front

theorem Loaded.ready (h : Loaded s r) : Stable s := by
  obtain ⟨x,_,v⟩ := h
  intro i l
  rw [v _ (by omega),row,left _ _ l]

theorem Loaded.replace (h : Loaded s r) (m : Nat) :
    ∃ x,Onward x ∧ ∀ i : Int,i≤m → s i=row (train r x) i := by
  obtain ⟨x,u,v⟩ := h
  let t : Row := fun j => s (j+↑(15*r:Nat))
  let z := capture t (m+38)
  have a : Match z x 38 := by
    intro j l
    rw [show z=capture t (m+38) by rfl,captured _ _ _ (by omega)]
    unfold t
    rw [v _ (by omega),shiftTrain,shift,Int.add_sub_cancel,row,right]
  refine ⟨z,by unfold Onward;rw [a.clip];exact u,?_⟩
  intro i l
  rw [shiftTrain,shift]
  by_cases b : i≤↑(15*r:Nat)
  · rw [v _ (by omega),shiftTrain,shift,row,row,left _ _ (by omega),left _ _ (by omega)]
  obtain ⟨j,e⟩ : ∃ j : Nat,i-↑(15*r:Nat)=1+↑j := ⟨(i-↑(15*r:Nat)-1).toNat,by omega⟩
  rw [e,row,right,show z=capture t (m+38) by rfl,captured _ _ _ (by omega)]
  unfold t
  rw [show 1+↑j+↑(15*r:Nat)=i by omega]

theorem Loaded.site (h : Loaded s (r+2)) : s (Rotor.site r)=true := by
  obtain ⟨x,_,v⟩ := h
  rw [v _ (by unfold Rotor.site;omega),command]

theorem lift {y z : Row} {x m : Nat} (h : ∀ i : Int,i≤m → y i=z i)
    (a : 15*r+38+d≤m) (e : Onward x) (g : Gap z d (row (train r x))) :
    Crossing y d r := by
  constructor
  · intro i l
    have q := g.silent _ l
    rw [Watched.alarm_iff] at q ⊢
    rw [cone h _ 0 (by omega),cone h _ 1 (by omega)]
    exact q
  refine ⟨x,e,?_⟩
  intro i l
  rw [cone h _ i (by omega),g.eq]

theorem Loaded.advance (h : Loaded s (r+2)) (b : Bool) :
    Crossing (act r b s) (length b) r := by
  let m := 15*r+38+length b
  obtain ⟨x,u,v⟩ := h.replace m
  obtain ⟨y,e,g⟩ := both u r b
  refine lift (m:=m) ?_ (Nat.le_refl _) e g
  intro i l
  cases b <;> simp [act,flip,v i l]

theorem trainAdd (r n x : Nat) : train r (train n x)=train (r+n) x := by
  induction r with
  | zero => rw [Nat.zero_add];rfl
  | succ r ih => rw [train,ih,Nat.add_right_comm r 1 n,train]

theorem Loaded.carry {n : Nat} (h : Loaded s (r+n)) :
    Crossing s (70*n) r := by
  let m := 15*r+38+70*n
  obtain ⟨x,u,v⟩ := h.replace m
  obtain ⟨y,e,g⟩ := u.carry n
  have b := transport r g
  rw [trainAdd] at b
  exact lift v (Nat.le_refl _) e b

theorem Loaded.first (h : Loaded s r) : First s (70*r) := by
  obtain ⟨x,u,v⟩ := h.replace (70*r+1)
  exact localFirst v (by omega) (u.delayed r)

end Rule30.Watched.Control.Seven.Edge.Rotor
