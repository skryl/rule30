import Rule30.TrackChimeFrostFlightRaw

/-! On every active launch, including the zero launch, the physical
11 header travels west until its first failed hop. The struck
half of the pair identifies the ray exactly. -/
namespace Rule30.TrackChime.Frost.Flight
open HiddenTile.Ivy.Fifo (Word)
open Divider (origin Wire Train)
set_option Elab.async false
set_option maxHeartbeats 500000

def west (n k : Nat) : Int := ↑n+15-↑k
def left (x : Row) (n k : Nat) := run x (n+k) (west n k)
def right (x : Row) (n k : Nat) := run x (n+k) (west n k+1)
def pair (x : Row) (n k : Nat) := left x n k && right x n k

theorem transport (x : Row) (n k : Nat) (g : left x n k=true) :
    left x n (k+1)=(!run x (n+k) (west n k-2)) ∧
    right x n (k+1)=(!run x (n+k) (west n k-1)) := by
  unfold left at g
  simp only [left,right,west,Nat.add_assoc] at g ⊢
  rw [←Nat.add_assoc,run]
  simp only [Rule30.step,localRule,show (n:Int)+15-↑(k+1:Nat)+1=↑n+15-↑k by omega,
    show (n:Int)+15-↑(k+1:Nat)=↑n+15-↑k-1 by omega,g,Int.sub_add_cancel,
    show (n:Int)+15-↑k-1-1=↑n+15-↑k-2 by omega,Bool.or_true,Bool.true_or,Bool.xor_true]
  exact ⟨True.intro,True.intro⟩

theorem readings (x : Row) (n i : Nat) :
    left x n (8+i)=echo x n (2*i+1) 8 ∧ right x n (8+i)=echo x n (2*i) 8 := by
  simp only [left,right,west,echo,lane,show (2*i+1)/2=i by omega,show 2*i/2=i by omega]
  constructor <;> congr 1 <;> omega

variable (p : CTS.Program) (w : Word) [layout : Layout p w]

theorem launch (n k : Nat) (g : Slate.start p w n=true) (a : 0<k) (b : k<8) :
    pair (row p w) n k=true := by
  have l := Pulse.edge (source p w n g (15-2*↑k) (by omega)) k
  have r := Pulse.edge (source p w n g (16-2*↑k) (by omega)) k
  rw [Pulse.column,show 15-2*(k:Int)+↑n+↑k=west n k by unfold west;omega,
    show 15-2*(k:Int)+↑k=15-↑k by omega,(edge p w |>.after k).1,Bool.xor_false] at l
  rw [Pulse.column,show 16-2*(k:Int)+↑n+↑k=west n k+1 by unfold west;omega,
    show 16-2*(k:Int)+↑k=15-↑k+1 by omega,nextHigh (edge p w) k a,Bool.xor_false] at r
  rw [pair,left,right,l,r]
  rfl

theorem powered (n j : Nat) :
    on p w n j=true ↔ Slate.start p w n=true ∧ ∀k,k<j → echo (row p w) n k 8=true := by
  induction j with
  | zero => simp [on]
  | succ j ih =>
    rw [on,Bool.and_eq_true,Bool.not_eq_true']
    constructor
    · rintro ⟨e,h⟩
      refine ⟨(ih.mp e).1,fun k l => ?_⟩
      by_cases q : k=j
      · rw [q,samples _ _ _ _ _ e (by decide),bit,h];rfl
      exact (ih.mp e).2 k (by omega)
    rintro ⟨e,h⟩
    have y := ih.mpr ⟨e,fun k l => h _ (by omega)⟩
    have z := h j (by omega)
    rw [samples _ _ _ _ _ y (by decide),decide_eq_true rfl,Bool.true_xor,Bool.not_eq_true'] at z
    exact ⟨y,z⟩

def travels (x : Row) (n k : Nat) := ∀u,0<u → u≤k → pair x n u=true

theorem flight (n i : Nat) (g : Slate.start p w n=true) :
    travels (row p w) n (7+i) ↔ on p w n (2*i)=true := by
  rw [powered]
  constructor
  · intro h
    refine ⟨g,fun j l => ?_⟩
    have y := (Bool.and_eq_true _ _).mp (h (8+j/2) (by omega) (by omega))
    have z := readings (row p w) n (j/2)
    by_cases e : j%2=0
    · rw [show j=2*(j/2) by omega];exact z.2.symm.trans y.2
    rw [show j=2*(j/2)+1 by omega]
    exact z.1.symm.trans y.1
  rintro ⟨_,h⟩ u l b
  by_cases e : u<8
  · exact launch _ _ _ _ g l e
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show 8≤u by omega)
  have z := readings (row p w) n v
  rw [pair,z.1,z.2,h _ (by omega),h _ (by omega)]
  rfl

theorem broken (n r b : Nat) (e : n=2^(origin p w+r)*b) (g : b%2=1) :
    let j := addr p w r
    travels (row p w) n (7+j/2) ∧ pair (row p w) n (8+j/2)=false ∧
    right (row p w) n (8+j/2)=decide (j%2=1) := by
  dsimp only
  have v := launched _ _ _ _ _ e
  refine ⟨(flight _ _ _ _ v).mpr ((runTo _ _ _ _ _ e g _).mpr (by omega)),?_,?_⟩
  · apply Bool.eq_false_iff.mpr
    intro a
    have q : travels (row p w) n (7+(addr p w r/2+1)) := by
      intro i l u
      by_cases s : i=8+addr p w r/2
      · exact s ▸ a
      exact (flight _ _ _ _ v).mpr ((runTo _ _ _ _ _ e g _).mpr (by omega :
        2*(addr p w r/2)≤addr p w r)) _ l (by omega)
    have := (runTo _ _ _ _ _ e g _).mp ((flight _ _ _ _ v).mp q)
    omega
  rw [(readings _ _ _).2,samples _ _ _ _ _ ((runTo _ _ _ _ _ e g _).mpr (by omega))
    (by decide),bit,window _ _ _ _ _ e g _ (by omega),decide_eq_true rfl,Bool.true_xor]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  omega

end Rule30.TrackChime.Frost.Flight
