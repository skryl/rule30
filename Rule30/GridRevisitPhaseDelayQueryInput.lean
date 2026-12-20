import Rule30.GridRevisitPhaseDelayQuery

/-!
The query board. All four streams have fixed slot addresses. A probe
clears one pin at initialization, independently of the two product
operands. Zero-extended finite data use one pair of common periodic
tails, even with an arbitrary probe mask.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Query
open HiddenFollow.Phase
open Seek (Bits selected Initial Stored pin)

def index (i : Int) := (i-24126).toNat/485418
def slot (a b f : Bool) : Row := fun i =>
  if i<31671 then Seek.cell f i
  else place (fun _ => false) 485418 4 (plate a b) i
def stock (a b f : Bits) : Row := fun i =>
  if i<24126 then place station 24126 4 header i
  else slot (a (index i)) (b (index i)) (f (index i)) ((i-24126)%485418)
def board (a b f z : Bits) : Row := fun i =>
  if i=pin (home (index i)) ∧ z (index i)=true then false else stock a b f i

variable {a b f z : Bits} {k : Nat} {i : Int}

theorem number (l : home k≤i) (r : i<home (k+1)) : index i=k := by
  unfold index home at *
  omega

theorem patch (a b f : Bits) (l : home k≤i) (r : i<home (k+1)) :
    stock a b f i=slot (a k) (b k) (f k) (i-home k) := by
  rw [stock,if_neg (by unfold home at *;omega),number l r,
    show (i-24126)%485418=i-home k by unfold home at *;omega]

theorem stored (a b f : Bits) (k : Nat) : Stored (stock a b f) (home k) (f k) := by
  have e : Cold (Seek.cell (f k)) 31671 4 (Seek.program (f k)) := cold _ _ _ _
  have u := Seek.shift e (home k)
  rw [Int.add_comm] at u
  refine Seek.window u (fun i l r => ?_)
  rw [(Seek.equal _).1] at l
  rw [patch a b f (k:=k) (by omega) (by unfold home at *;omega),slot,if_pos (by omega)]

theorem raw (a b f : Bits) (k : Nat) : stock a b f (pin (home k))=f k :=
  (stored a b f k).read

theorem write (a b f z : Bits) (l : home k≤i) (r : i<home (k+1)) :
    board a b f z i=if i=pin (home k) ∧ z k=true then false else stock a b f i := by
  rw [board,number l r]

theorem operands (a b f z : Bits) (k : Nat) :
    Cold (board a b f z) (home (k+1)) 4 (plate (a k) (b k)) := by
  have e := Seek.shift (cold (fun _ => false) 485418 4 (plate (a k) (b k))) (home k)
  rw [show 485418+home k=home (k+1) by unfold home;omega] at e
  refine Seek.window e (fun i l r => ?_)
  rw [(unit _ _).1,stride] at l
  rw [write a b f z (k:=k) (by omega) r,if_neg (by unfold pin;omega),
    patch a b f (k:=k) (by omega) r,slot,if_neg (by omega)]

theorem dormant (a b : Bits) (e : ¬selected f z k) :
    Stored (board a b f z) (home k) (f k) := by
  refine Seek.window (stored a b f k) (fun i l r => ?_)
  rw [(Seek.equal _).1] at l
  rw [write a b f z (k:=k) (by omega) (by unfold home at *;omega)]
  split
  · rename_i y
    rw [y.1,raw]
    exact Bool.eq_false_iff.mpr fun x => e ⟨x,y.2⟩
  rfl

theorem start (a b : Bits) (e : selected f z k) :
    Bridge.Arrival (board a b f z) (home k) 4 State.base 6732 := by
  have t := stored a b f k
  rw [e.1] at t
  refine t.launch (fun i l r => ?_)
  rw [write a b f z (k:=k) l (by unfold home at *;omega),e.2]
  simp only [and_true]

theorem footer (a b f z : Bits) (l : i<24126) :
    board a b f z i=place station 24126 4 header i := by
  rw [board,if_neg (by unfold home pin;omega),stock,if_pos l]

theorem left (a b f z : Bits) (l : i<0) : board a b f z i=station i := by
  rw [footer a b f z (by omega),untouched _ _ _ _ _ (.inl (by rw [cap.1];omega))]

theorem supply (a b f z : Bits) : Unary.Ahead (board a b f z) 0 18 loop := by
  have w := ahead []
  constructor
  · intro i l
    rw [left _ _ _ _ (by omega),←Delay.west [] _ (by omega)]
    exact w.1 i l
  intro n
  constructor
  · intro i l
    rw [left _ _ _ _ (by omega),←Delay.west [] _ (by omega)]
    exact (w.2 n).1 i l
  intro i l
  rw [left _ _ _ _ (by omega),←Delay.west [] _ (by omega)]
  exact (w.2 n).2 i l

theorem installed (a b f z : Bits) : Ready (board a b f z) a b f z :=
  ⟨supply a b f z,(cold _ _ _ _).congr (fun _ l => (footer a b f z l).symm),
    fun i => ⟨operands a b f z i,dormant a b,start a b⟩⟩

theorem right (z : Bits) (endpoints : ∀j,k≤j → a j=false ∧ b j=false ∧ f j=false)
    (l : home k≤i) : board a b f z i=slot false false false ((i-24126)%485418) := by
  have u : k≤index i := by unfold home index at *;omega
  obtain ⟨v,w,y⟩ := endpoints _ u
  have h : stock a b f i=slot false false false ((i-24126)%485418) := by
    rw [stock,if_neg (by unfold home at *;omega),v,w,y]
  rw [←h,board]
  split
  · rename_i e
    exact (congrArg (stock a b f) e.1 |>.trans ((raw _ _ _ _).trans y)).symm
  rfl

theorem fixed (a b f z : Bits) (l : i< -1194) :
    board a b f z (i-169422)=board a b f z i := by
  rw [left _ _ _ _ (by omega),left _ _ _ _ (by omega),Delay.fixed _ l]

theorem single (a b f : Bits) (k : Nat) :
    board a b f (Seek.ask k)=HiddenTile.Relay.put (stock a b f) (pin (home k)) false := by
  funext i
  simp only [board,HiddenTile.Relay.put,Seek.ask,decide_eq_true_eq]
  by_cases e : i=pin (home k)
  · have u : index i=k := number (by rw [e,pin];omega) (by rw [e,pin];unfold home;omega)
    rw [u,if_pos ⟨e,rfl⟩,if_pos e]
  rw [if_neg (by rintro ⟨h,rfl⟩;contradiction),if_neg e]

theorem query (a b f z : Bits) : Signal (board a b f z) ↔ ∃k,selected f z k :=
  (installed a b f z).decision

theorem access (a b f : Bits) (k : Nat) :
    Signal (HiddenTile.Relay.put (stock a b f) (pin (home k)) false) ↔ f k=true := by
  rw [←single,query]
  simp [selected,Seek.ask]

theorem prefix_bit (a b : Bits) (g : f k=true) :
    let x := HiddenTile.Relay.put (stock a b f) (pin (home k)) false
    let t := time (10+beats a b k)
    let d := decide (weight a b k%2=0)
    (∀i,i<t → ∀u,¬Scan.Mark (run x i) (-175) u) ∧
    (∀u, Scan.Mark (run x t) (-175) u ↔ u=d) ∧
    Unary.Live (run x t) (-694) d loop ∧
    ∀n,run x (t+7484*n) (-175-2482*↑n)=(d ^^ !bit n) := by
  rw [←single]
  apply (installed a b f (Seek.ask k)).report
  exact ⟨⟨g,by simp [Seek.ask]⟩,fun i l h => by have := h.2;simp [Seek.ask] at this;omega⟩

end Rule30.Grid.Revisit.PhaseCounter.Delay.Query
