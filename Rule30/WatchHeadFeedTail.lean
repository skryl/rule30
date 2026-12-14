import Rule30.WatchHeadFeedEdit
import Rule30.Quad.GliderChoiceSeed

/-!
A backward synchronization lemma for the tape with variable transfer
times. Even when the two bits above a waiting transfer are unknown,
its first 25 output bits determine the bottom two input bits. Thus
one complete station suffices to absorb each inverse tick.
-/
namespace Rule30.HeadFeed
open Ruler (frame add origin)
open Packet
open Quad.Glider
open Quad.Glider.Courier (Below)
open Quad.Glider.Choice (Tape Station Block Stream Kind road lane tile site)

variable {x y : Row} {j : Int} {r t : Nat} {s : Stream} {d : Choice.Pair}

theorem readStation (h : Station x j r d) (k : Int) (lo : j-9266≤k) (hi : k<j) :
    x k=lane d r (k-j) := by
  rw [lane]
  split
  · have e := h.send (k-j+9266).toNat (by rw [Kind.width];omega)
    rw [show j-9266+↑(k-j+9266).toNat=k by omega] at e
    exact e.symm
  split
  · have e := h.memory (k-j+5506).toNat (by rw [Choice.data,Kind.width];omega)
    rw [show j-5506+↑(k-j+5506).toNat=k by omega] at e
    exact e.symm
  have e := h.front (k-j+2753).toNat (by rw [Kind.width];omega)
  rw [show j-2753+↑(k-j+2753).toNat=k by omega] at e
  exact e.symm

theorem readTape (h : Tape x j r s) (k : Int) (hk : k<j) :
    x k=road s r (k-j) := by
  let i := (-1-(k-j)).toNat/9266
  have a := readStation (h i) k (by unfold site i;omega) (by unfold site i;omega)
  rw [show k-site j i=k-j-site 0 i by unfold site;omega] at a
  exact a

private def invert (a : Nat) : Nat → Bool → Bool → Bool × Bool
  | 0,b,c => (b,c)
  | n+1,b,c => invert a n (localRule (a.testBit n) b c) b

private theorem recover {n a : Nat} (h : Has (frame x 1) j n a) :
    (x j,x (j+1))=invert a n (x (j+n)) (x (j+n+1)) := by
  induction n with
  | zero => simp [invert]
  | succ n ih =>
    have e := h n (by omega)
    rw [Courier.tick] at e
    rw [invert,e,show j+↑(n+1:Nat)=j+↑n+1 by omega,
      show j+↑n+1+1=j+↑n+2 by omega,Courier.cancel]
    exact ih (fun i hi => h _ (by omega))

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3000000 in
private theorem pairs (i : Fin 46) (b c : Bool) :
    invert (tile .send (i.val+1)) 25 b c =
      ((tile .send i.val).testBit 0,(tile .send i.val).testBit 1) := by
  decide +revert +kernel

theorem synchronize (h : Block (frame x 1) j .send (r+1)) :
    (x j,x (j+1))=((tile .send r).testBit 0,(tile .send r).testBit 1) := by
  have a : Has (frame x 1) j 25 (tile .send (r+1)) := fun i hi =>
    h i (by rw [Kind.width];omega)
  rw [recover a]
  have e := pairs ⟨r%46,Nat.mod_lt _ (by decide)⟩ (x (j+25)) (x (j+25+1))
  simpa only [tile,Nat.mod_mod,Nat.mod_add_mod] using e

theorem previous (h : Tape (frame x 1) j r s) :
    Tape x (j-9266) (r+41) (Choice.drop s 1) := by
  let p := r+45
  let z : Row := fun k =>
    if k<j then road s p (k-j) else (Table.line (44+p)).testBit (k-j).toNat
  have a : Tape z j p s := by
    apply Tape.of_road
    intro i hi
    simp [z,hi]
  have b : Has z j 2 (Table.line (44+p)) := by
    intro i hi
    simp [z,show ¬j+↑i<j by omega,show (j+↑i-j).toNat=i by omega]
  have u := a.move b
  have v := h.align (u:=p+1) (by unfold p;omega)
  have e := v.head.send
  have f := u.head.send
  rw [show p+1+4=p+4+1 by omega] at e f
  have eq := (synchronize e).trans (synchronize f).symm
  have g : Below (frame x 1) (frame z 1) (j-9266) := by
    intro i hi
    exact (readTape v i (by omega)).trans (readTape u i (by omega)).symm
  have l := g.back (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  exact (a.tail.keep l).align (by unfold p;omega)

theorem backward (h : Tape (frame x t) j r s) :
    Tape x (site j t) (r+41*t) (Choice.drop s t) := by
  induction t generalizing j r s with
  | zero =>
    rw [origin] at h
    rw [show Choice.drop s 0=s by funext i;simp [Choice.drop]]
    simpa [site] using h
  | succ t ih =>
    rw [add] at h
    have a := ih (previous h)
    rwa [Choice.drop_add,show (1:Nat)+t=t+1 by omega,
      show site (j-9266) t=site j (t+1) by unfold site;omega,
      show r+41+41*t=r+41*(t+1) by omega] at a

end Rule30.HeadFeed
