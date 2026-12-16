import Rule30.DoubleRelayBobbinEdgeStream

/-! Finite, executable tests on the latest eighteen samples. Slot zero
holds the newest sample. There is no program phase in the window. -/
namespace Rule30.DoubleRelay.Bobbin.Eight.Edge
set_option Elab.async false

abbrev Window := Fin 18 → Bool

def window (x : Nat → Bool) (t : Nat) : Window := fun i =>
  if i.val≤t then x (t-i.val) else false

def slide (w : Window) (b : Bool) : Window := fun i =>
  if i.val=0 then b else w ⟨i.val-1,by omega⟩

def send (w : Window) := w 0 && (w 1 || w 2)
def receive (w : Window) :=
  w 0 && w 9 && decide (∀i : Fin 18,0<i.val → i.val<9 → w i=false)

theorem startup (x : Nat → Bool) :
    slide (fun _ => false) (x 0)=window x 0 := by
  funext i
  by_cases e : i.val=0
  · simp [slide,window,e]
  simp [slide,window,e,show ¬i.val≤0 by omega]

theorem sliding (x : Nat → Bool) (t : Nat) :
    slide (window x t) (x (t+1))=window x (t+1) := by
  funext i
  unfold slide window
  split
  · rename_i h
    rw [if_pos (by omega),h,Nat.sub_zero]
  change (if i.val-1≤t then x (t-(i.val-1)) else false)=_
  split <;> split <;> first | rfl | omega | congr 1 <;> omega

private theorem recent (x : Nat → Bool) (t : Nat) : window x t 0=x t := by
  simp [window]

theorem sent (x : Nat → Bool) (t : Nat) :
    send (window x t)=true ↔ Short x t := by
  rw [send,Bool.and_eq_true,Bool.or_eq_true,recent]
  change x t=true ∧ ((if 1≤t then x (t-1) else false)=true ∨
    (if 2≤t then x (t-2) else false)=true) ↔ Short x t
  constructor
  · rintro ⟨a,g⟩
    by_cases b : 1≤t ∧ x (t-1)=true
    · refine ⟨t-1,1,⟨by decide,b.2,?_,by intros;omega⟩,by decide,by omega⟩
      rwa [Nat.sub_add_cancel b.1]
    have c : 2≤t ∧ x (t-2)=true := by
      rcases g with g|g <;> split at g <;> simp_all
    refine ⟨t-2,2,⟨by decide,c.2,?_,?_⟩,by decide,by omega⟩
    · rwa [Nat.sub_add_cancel c.1]
    intro i l u
    rw [show t-2+i=t-1 by omega]
    exact fun z => b ⟨by omega,z⟩
  rintro ⟨a,r,g,l,rfl⟩
  refine ⟨g.2.2.1,?_⟩
  have p := g.1
  rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
  · left;rw [if_pos (by omega),Nat.add_sub_cancel];exact g.2.1
  right;rw [if_pos (by omega),Nat.add_sub_cancel];exact g.2.1

theorem received (x : Nat → Bool) (t : Nat) :
    receive (window x t)=true ↔ ∃u,t=u+1 ∧ Long x u := by
  rw [receive,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,recent]
  change ((x t=true ∧ (if 9≤t then x (t-9) else false)=true) ∧
      ∀i : Fin 18,0<i.val → i.val<9 → window x t i=false) ↔ _
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    have q : 9≤t := by split at b <;> simp_all
    rw [if_pos q] at b
    refine ⟨t-1,by omega,t-9,⟨by decide,b,?_,?_⟩,by omega⟩
    · rwa [Nat.sub_add_cancel q]
    intro i l r
    have g := e ⟨9-i,by omega⟩ (by change 0<9-i;omega) (by change 9-i<9;omega)
    change (if 9-i≤t then x (t-(9-i)) else false)=false at g
    rw [if_pos (by omega),show t-(9-i)=t-9+i by omega] at g
    exact fun z => by rw [z] at g;contradiction
  rintro ⟨u,rfl,a,g,rfl⟩
  refine ⟨⟨g.2.2.1,?_⟩,?_⟩
  · rw [if_pos (by omega),show a+8+1-9=a by omega];exact g.2.1
  intro i l r
  rw [window,if_pos (by omega),show a+8+1-i.val=a+(9-i.val) by omega]
  exact Bool.eq_false_iff.mpr (g.2.2.2 _ (by omega) (by omega))

end Rule30.DoubleRelay.Bobbin.Eight.Edge
