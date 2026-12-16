import Rule30.ForwardLoomBobbinAperture

/-! The width, each input aperture and all program records depend
on the number of inputs and the gate list. Swapping the two ends
of an input aperture changes only that operand. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Action
open HiddenTile.Ivy.Fifo (Word)

def bank (k m i : Nat) : Word → Word
  | [] => []
  | x::xs => bank k m (i+3) xs++slotCode k [] (pulse i (3*xs.length+2+m)) x

theorem bank.width (k m i : Nat) (u v : Word) (l : u.length=v.length) :
    (bank k m i u).length=(bank k m i v).length := by
  induction u generalizing v i with
  | nil => cases v with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases v with
    | nil => contradiction
    | cons y ys =>
      have e : xs.length=ys.length := by simpa using l
      rw [bank,bank,List.length_append,List.length_append,ih _ _ e,
        slotCode.length,slotCode.length,e]

theorem bank.correct (k m i : Nat) (u : Word) :
    (count 1 (bank k m i u)).write=1 ∧
      Near k 0 (count 1 (bank k m i u)).ones (inputs i m (spread u)) := by
  induction u generalizing i with
  | nil => exact ⟨rfl,Near.refl _ _ _⟩
  | cons x xs ih =>
    let p := pulse i (3*xs.length+2+m)
    have e : inputs i m (spread (x::xs))=
        inputs (i+3) m (spread xs)++(if x then p else []) := by
      rw [spread,inputs,inputs,inputs]
      simp only [block,if_neg (by decide : ¬false=true),List.append_nil,List.length_cons,
        spread.length]
      rfl
    rw [bank,count.append,(ih (i+3)).1,e]
    have q := slotCode.action k [] p x
    exact ⟨q.1,(ih _).2.prod q.2⟩

theorem labels.ready (w : Tape) : count 1 (labels w)=⟨1,w⟩ := by
  induction w with
  | nil => rfl
  | cons r w ih =>
    rw [labels,List.flatMap_cons,←labels,count.append,(label.ok r).2,ih]
    rfl

def lead (n : Nat) := a++inv (3*n+1) a ++ normal 0 0 (0::offsets n)
def post (r : Nat) (gs : List Gate) :=
  program (3*r) (fun _=>0) (guarded gs)++
    inv (3*(r+gs.length)+1) (normal 0 1 (offsets (r+gs.length)))

def pattern (u : Word) (gs : List Gate) :=
  let n := u.length+gs.length
  labels (lead n)++bank (3*n+1) (guarded gs).length 0 u++labels (post u.length gs)++trailer

def board (u : Word) (gs : List Gate) := load (pattern u gs)

theorem width (u v : Word) (gs : List Gate) (l : u.length=v.length) :
    (board u gs).length=(board v gs).length := by
  simp only [board,load.length,pattern,List.length_append,l,bank.width _ _ _ u v l]

theorem compiled (u : Word) (gs : List Gate) :
    let n := u.length+gs.length
    let s := turns (scan 0 (board u gs)) 2
    s.write=0 ∧ front s 0 ∧ Near (3*n+1) 0 s.ones (signalPlan u gs) := by
  dsimp only
  rw [board,transduction,pattern]
  let n := u.length+gs.length
  let k := 3*n+1
  let m := (guarded gs).length
  let ys := (count 1 (bank k m 0 u)).ones
  have q := bank.correct k m 0 u
  have h : count 1 (labels (lead n)++bank k m 0 u++labels (post u.length gs)++trailer)=
      ⟨0,lead n++ys++post u.length gs⟩ := by
    rw [count.append,count.append,count.append,labels.ready]
    simp only [pre,q.1,labels.ready,show count 1 trailer=⟨0,[]⟩ from rfl,List.append_nil]
    rfl
  rw [h]
  refine ⟨rfl,⟨_,rfl⟩,?_⟩
  have t := (q.2.left (lead n)).right (post u.length gs)
  simpa only [signalPlan,packet,spread.length,List.append_assoc,lead,post,n,k,m,ys] using t

end Rule30.ForwardLoom.Bobbin.Fifo.Action
