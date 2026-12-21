import Rule30.BobbinLogicReturnCyclerTwinWave

/-! A literal bank of repeated blocks returns on one branch.
On the other branch the first regenerated label changes. The
passage test can use these equations directly, without computing
the four large inputs separately. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Action (act below rep)
open Calls.Ages
open Drift (Sends)
set_option Elab.async false
set_option maxRecDepth 24000

theorem clockOf {p q : Digit} {s w : Tape} (e : p::act w s=s++[q]) :
    clock ⟨p,w⟩ s.length=s := by
  induction s generalizing p w with
  | nil => rfl
  | cons i s ih =>
    rw [List.cons_append,List.cons.injEq] at e
    obtain ⟨rfl,e⟩ := e
    rw [List.length_cons,clock]
    exact congrArg (List.cons _) (ih e)

theorem given {s : Tape} {q : Digit} {live : Bool} {f g : Frame}
    (p : s=4::s.tail)
    (m : (below ([2]++f.front) s).head?=some (mark (!live)))
    (r : live=true → q=4)
    (e : ∀x y, Point live s (s.tail++[q]) (word (tag f) x y) (word (tag g) x y)) :
    passage s.length live f g := by
  have j : 4::act ([2]++word f 0 0) s=s++[q] := by
    rw [←tagWord,(e 0 0).1,←List.cons_append]
    exact congrArg (fun v : Tape => v++[q]) p.symm
  have i : clock (board (word f 0 0)) s.length=s := clockOf j
  have t : (turns (board (word f 0 0)) s.length).write=q :=
    congrArg State.write (Scale.closes j)
  unfold passage
  dsimp only
  rw [i,t]
  exact ⟨p,m,r,full.mpr e⟩

namespace Wave

theorem returned (n : Nat) : Sends rest (bank n) rest (bank n) :=
  Scale.copies (Scale.copies one 25) n

theorem quiet (n : Nat) : act (bank n) testAt=testAt :=
  (Scale.copies ⟨stable,rfl⟩ n).1

theorem empty (n : Nat) : Fold.Same (count (5*n)) [] := by
  have a : Fold.Same (rep pulse 5) [] := by unfold Fold.Same;decide +kernel
  rw [count,rep.mul]
  induction n with
  | zero => rfl
  | succ n ih => exact a.join ih

def bare (n : Nat) := prefixWord++bank n++tail
def frame (n m : Nat) := prefixWord++bank n++count m++tail

theorem play (n : Nat) : Sends low (bare n) (low.tail++[4]) (bare n) :=
  (enters.join (returned n)).join leaves

theorem omitted (n y : Nat) : Fold.Same (frame n (5*y)) (bare n) := by
  have a := ((Fold.Same.refl (prefixWord++bank n)).join (empty y)).join (Fold.Same.refl tail)
  rw [List.append_nil] at a
  exact a

theorem pass (n y : Nat) : Sends low (frame n (5*y)) (low.tail++[4]) (bare n) := by
  have e := omitted n y
  exact ⟨(Normal.same e _).trans (play n).1,
    (sameOutput e (show low=4::low.tail from rfl)).trans (play n).2⟩

theorem fail (n y : Nat) : act (frame n (5*y+1)) high=high.tail++[0] := by
  have i : count (5*y+1)=count (5*y)++pulse := Action.rep.back _ _
  rw [frame,i,Action.append,Action.append,Action.append,Action.append,terminal.1,
    quiet,Normal.same (empty y),Action.none,←Action.append]
  exact shift

def ask (b : Bool) : Frame := ⟨control,rep unit 5,bank (cell b),pulse,tail⟩
def back : Frame := ⟨control,unit,[],[],tail⟩

theorem askWord (b : Bool) (x y : Nat) :
    word (tag (ask b)) x y=frame (5*x+cell b) y := by
  simp only [word,tag,ask,frame,prefixWord,bank,count,rep.add,rep.mul,List.append_assoc]

theorem backWord (x y : Nat) : word (tag back) x y=bare x := by
  have e : rep [] y=[] := by
    induction y with
    | zero => rfl
    | succ _ ih => exact ih
  simp only [word,tag,back,bare,prefixWord,bank,e,List.append_nil]

end Wave
end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
