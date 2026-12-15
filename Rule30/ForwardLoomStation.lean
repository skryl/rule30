import Rule30.ForwardLoomCorridor

/-!
A continuously watched station, with two independent literal alarms.
The first horizontal word and the first time word finish on the same
tick. Their definitions have no phase guard, data length or enable bit.
-/
namespace Rule30.ForwardLoom.Corridor

def spatial (x : Row) (t : Nat) : Prop :=
  ∀ i : Fin 7, run x t (↑i.val-6)=(81:Nat).testBit i.val

def temporal (x : Row) (t : Nat) : Prop :=
  7≤t ∧ ∀ i : Fin 8, run x (t-7+i.val) 0=(156:Nat).testBit i.val

def First (P : Nat → Prop) (t : Nat) := P t ∧ ∀ s<t, ¬P s

def Both (x : Row) (t : Nat) := First (spatial x) t ∧ First (temporal x) t

variable {x : Row} {t : Nat}

private theorem excludeSpace : ∀ d : Fin 141, ¬(∀ i : Fin 7,
    base (↑d.val+↑i.val)=(81:Nat).testBit i.val) := by decide +kernel

private theorem excludeTime : ∀ d : Fin 141, ¬(∀ i : Fin 8,
    base (↑d.val-23*↑i.val)=(156:Nat).testBit i.val) := by decide +kernel

theorem quiet (h : ∀ s≤t, ∀ i≤(0:Int), run x s i=wall (23*↑s) i) :
    ¬spatial x t ∧ ¬temporal x t := by
  constructor
  · intro r
    let d : Fin 141 := ⟨((-6-23*↑t:Int)%141).toNat, by omega⟩
    apply excludeSpace d
    intro i
    rw [←r,h _ (by omega) _ (by omega),wall]
    apply period
    dsimp [d]
    omega
  intro r
  have := r.1
  let d : Fin 141 := ⟨((-23*↑(t-7:Nat):Int)%141).toNat, by omega⟩
  apply excludeTime d
  intro i
  rw [←r.2,h _ (by omega) _ (by omega),wall]
  apply period
  dsimp [d]
  omega

theorem silence (t : Nat) : ¬spatial (wall 0) t ∧ ¬temporal (wall 0) t := by
  apply quiet
  intro s _ i _
  rw [travel,Int.zero_add]

private theorem hitSpace : ∀ i : Fin 7,
    (if i.val=6 then true else base (↑i.val-6))=(81:Nat).testBit i.val := by
  decide +kernel

private theorem hitTime : ∀ i : Fin 8,
    (if i.val=7 then true else base (23*(7-↑i.val)))=(156:Nat).testBit i.val := by
  decide +kernel

theorem report (ht : 7≤t) (hp : t%141=0)
    (h : ∀ s<t, ∀ i≤(0:Int), run x s i=wall (23*↑s) i)
    (g : Pulse (run x t) 0) : Both x t := by
  have no (s : Nat) (hs : s<t) := quiet (t:=s) (x:=x) (fun u hu => h u (by omega))
  refine ⟨⟨?_,fun s hs => (no s hs).1⟩,⟨⟨ht,?_⟩,fun s hs => (no s hs).2⟩⟩
  · intro i
    rw [←hitSpace]
    split
    · rw [show (↑i.val:Int)-6=0 by omega,g.change]
    rw [g.west _ (by omega),wall,Int.sub_zero]
  intro i
  rw [←hitTime]
  split
  · rw [show t-7+i.val=t by omega,g.change]
  rw [h _ (by omega) _ (by omega),wall]
  apply period
  omega

theorem arrival (k : Nat) (hk : 2≤k) (h : Pulse x (3*↑k)) (hp : k%47=0) :
    Both x (6*k) := by
  apply report (by omega) (by omega)
  · intro s hs i hi
    rw [h.before k s hs i (by omega),wall,wall]
    apply period
    omega
  simpa using h.flight k

end Rule30.ForwardLoom.Corridor
