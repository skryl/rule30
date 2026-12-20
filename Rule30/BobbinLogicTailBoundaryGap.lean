import Rule30.BobbinLogicTailBoundaryRead

/-! Exact gap between the ordinary five-rule source and the proposed
boundary port. Cursor correction modulo five is necessary and sufficient
for the high ancestry at each cut. The raw delimiter requires additional
clearance independently. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary
open HiddenTile.Ivy.Fifo (Word line)
open Action (rep)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem offset (i : PC) (n d : Nat) :
    scan (port i.val) (copies (body i.val) n++List.replicate d false)=
      ⟨port i.val+phase d,rep (row (i.val+1)) n⟩ := by
  have a := repeated (step i).1 n
  rw [send,batches] at a
  rw [scan.append]
  unfold body
  rw [a,blank,pre,List.append_nil]

theorem needed (i : PC) (n d : Nat) :
    scan (port i.val) (copies (body i.val) n++List.replicate d false)=
      ⟨port (i.val+1),rep (row (i.val+1)) n⟩ ↔ phase d=delta i := by
  rw [offset,←(step i).2.1]
  have cancel (p q r : Digit) : p+q=p+r ↔ q=r := by decide +revert
  simp only [State.mk.injEq,and_true,cancel]

theorem plain (n : Nat) :
    let w := (seed (5*n)).2
    read w (stamp w 1)=⟨4,rep (row 1) n⟩ ∧
    read w (stamp w 2)=⟨4,rep (row 2) n⟩ ∧
    line source w (stamp w 3)=copies (body 2) n ∧
    read w (stamp w 3)=⟨4,rep (send 4 (row 2)).ones n⟩ := by
  let w := (seed (5*n)).2
  have z : scan 0 w=⟨4,rep (row 0) n⟩ := by
    dsimp only [w,seed]
    rw [scan.append,packets,Energy.install,close,pre,List.append_nil,rep.mul]
    rfl
  have r1 : read w (stamp w 1)=⟨4,rep (row 1) n⟩ := by
    rw [Fifo.exact,z]
    exact repeated (step 0).1 n
  have r2 : read w (stamp w 2)=⟨4,rep (row 2) n⟩ := by
    rw [stamp,generation,r1]
    exact repeated (step 1).1 n
  refine ⟨r1,r2,?_,?_⟩
  · change line source w (stamp w 3)=_
    rw [stamp,produced,r2]
    exact batches _ _
  · change read w (stamp w 3)=_
    rw [stamp,generation,r2]
    exact repeated (show send 4 (row 2)=⟨4,(send 4 (row 2)).ones⟩ by decide +kernel) n

theorem difference (n : Nat) (h : 0<n) :
    let x := seed (5*n)
    let y := after x 3
    let s := read x.2 (stamp x.2 3)
    let r := scan y.1.pos y.2
    s.write=4 ∧ r.write=1 ∧ s.ones.head?=some 1 ∧ r.ones.head?=some 3 := by
  let x := seed (5*n)
  have a : At x (index 0) ⟨port 0,rep (row 0) n⟩ := by
    have c := loaded (5*n) (by omega)
    unfold Ready at c
    rw [rep.mul] at c
    exact c
  have b := progress h (by decide) (progress h (by decide) (progress h (by decide) a))
  have r : scan (after x 3).1.pos (after x 3).2=⟨1,rep (row 3) n⟩ := b.payload
  dsimp only
  rw [(plain n).2.2.2]
  change _ ∧ (scan (after x 3).1.pos (after x 3).2).write=_ ∧ _ ∧
    (scan (after x 3).1.pos (after x 3).2).ones.head?=_
  rw [r]
  cases n with
  | zero => contradiction
  | succ n => exact ⟨rfl,rfl,rfl,rfl⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Boundary
