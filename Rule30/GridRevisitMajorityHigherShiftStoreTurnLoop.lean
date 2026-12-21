import Rule30.GridRevisitMajorityHigherShiftStoreTurn
import Rule30.PacketSpatial

/-!
Close the register into a self-supplied motion. The same diagonal
tape returns after thirteen ticks and nine sites to the west. A
spatial period on the initial western half-line then follows from
left permutivity. The initial east can be blank throughout.
-/
namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
open Diagonal (Digit Tape)
open Diagonal.Packets (readAt recover read_equal)
open Fan (prepend across)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option Elab.async false

def matchTo (f g : Tape) (n : Nat) := ∀i<n,f i=g i
variable {n m k : Nat} {f g : Tape} {x : Row} {p : Int}

theorem matchTo.pre (h : matchTo f g n) (v : List Digit) :
    matchTo (prepend v f) (prepend v g) (v.length+n) := by
  intro i l
  by_cases e : i<v.length
  · rw [prepend,prepend,dif_pos e,dif_pos e]
  rw [prepend,prepend,dif_neg e,dif_neg e,h _ (by omega)]

theorem inward (h : matchTo f g (k+n)) :
    matchTo (recover f k) (recover g k) n := by
  induction k generalizing n with
  | zero => rw [Nat.zero_add] at h;exact h
  | succ k ih =>
    have e := ih (n:=n+1) (by rw [show k+(n+1)=k+1+n by omega];exact h)
    intro i l
    rw [recover,recover,Diagonal.Packets.inward,Diagonal.Packets.inward,
      Diagonal.Sections.drop,Diagonal.Sections.drop,Nat.add_comm 1,
      Diagonal.undo,Diagonal.undo,e i (by omega),e (i+1) (by omega)]

theorem contract (h : matchTo f g n) : matchTo (stage f) (stage g) (n+1) := by
  have a : matchTo (across edge (prepend four f)) (across edge (prepend four g)) (four.length+n) :=
    inward ((h.pre four).pre edge)
  intro i l
  exact a.pre start i (by rw [times.1];omega)

def approx : Nat → Tape
  | 0 => fun _=> (false,false)
  | n+1 => stage (approx n)

theorem stable (h : n≤m) : matchTo (approx n) (approx m) n := by
  induction n generalizing m with
  | zero => intro i l;omega
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => exact contract (ih (by omega))

def supply : Tape := fun i=>approx (i+1) i

theorem limit (m : Nat) : matchTo (approx m) supply m := by
  intro i l
  exact (stable (show i+1≤m by omega) i (by omega)).symm

theorem unroll : supply=stage supply := by
  funext i
  exact contract (limit i) i (by omega)

def Live (x : Row) (p : Int) (n : Nat) := State x p (n.testBit 0) (n.testBit 1) supply

theorem successor (n : Nat) :
    (n+1).testBit 0=(!n.testBit 0) ∧ (n+1).testBit 1=(n.testBit 1 ^^ n.testBit 0) := by
  simp only [Nat.testBit_succ,Nat.testBit_zero]
  apply And.intro <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

theorem Live.next (h : Live x p n) : Live (run x 13) (p-9) (n+1) := by
  rw [Live,unroll] at h
  rw [Live,(successor n).1,(successor n).2]
  exact h.advance

theorem Live.every (h : Live x p n) (k : Nat) :
    Live (run x (13*k)) (p-9*k) (n+k) := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    have e := ih.next
    rw [←run_add,show 13*k+13=13*(k+1) by omega,
      show p-9*k-9=p-9*↑(k+1:Nat) by omega] at e
    exact e

theorem Live.visit (h : Live x p n) (k : Nat) :
    Ready (run x (13*k+7)) (p-9*k-3) ((n+k).testBit 0) ((n+k).testBit 1)
      ((n+k).testBit 1) supply := by
  have e := h.every k
  rw [Live,unroll] at e
  rw [run_add]
  exact e.enter

def board (p : Int) (n : Nat) : Row := fun i=>
  if i<p then Fan.entry p false supply i else
    if p+6<i then false else (pair (n.testBit 0) (n.testBit 1)).bits.testBit (i-p).toNat

theorem beginAt (p : Int) (n : Nat) : Live (board p n) p n := by
  constructor
  · intro i e
    change i<7 at e
    rw [board,if_neg (by omega),if_neg (by omega),show (p+↑i-p).toNat=i by omega]
  have a : ∀i<p,board p n i=Fan.entry p false supply i := by
    intro i e;rw [board,if_pos e]
  rw [Fan.leftRead a,Fan.entrance]

theorem returnedWest (h : Live x p n) (i : Int) (e : i≤p-23) :
    Diagonal.Packets.Ground.right x 13 i=Diagonal.Packets.Ground.right x 0 (i+22) := by
  have a := h.next
  unfold Live at h a
  have d := read_equal (a.stock.trans h.stock.symm) (i+13) (by omega)
  rw [show i+13-(p-9-1)+(p-1)=i+22 by omega] at d
  simpa [Diagonal.Packets.Ground.right,run] using d

theorem west (h : Live x p n) : Diagonal.Packets.Spatial.Repeats x (p-23) (2^26) := by
  exact (Diagonal.Packets.Spatial.determines (d:=22) (s:=0) (t:=13)
    (by decide) (by decide) (returnedWest h)).repeats

theorem periodic (p : Int) : ∃s d : Nat,0<d ∧ s+d≤2^26 ∧
    (∀n i,i≤p-23-s → board p n (i-d)=board p n i) ∧
      ∀n i,p+6<i → board p n i=false := by
  obtain ⟨s,d,f,g,r⟩ := west (beginAt p 0)
  refine ⟨s,d,f,g,?_,?_⟩
  · intro n i l
    have j := r i l
    rw [board,board,if_pos (by omega),if_pos (by omega)] at j ⊢
    exact j
  intro n i e;rw [board,if_neg (by omega),if_pos e]

end Rule30.Grid.Revisit.Majority.Higher.Shift.Store.Turn
