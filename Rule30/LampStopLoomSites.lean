import Rule30.LampStopLoom

/-!
Every initial site can depend on at most one input letter. Given any
input and fewer probes than its length, changing one unseen letter
keeps all probe values but reverses the eventual physical alarm.
-/
namespace Rule30.LampStop.Loom
open Packet TritLatch TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def packet (m : Nat) (i : Int) := (origin m-i-1).toNat/326
def address (n l : Nat) (i : Int) := packet (width n l) i/(8*(n+1))

variable {u v : Commands} {n : Nat} {i : Int} {a c : Word} {b e : Bool}

private theorem agree (w : Commands) (p q : Nat → Fin 3) (j : Nat) (l : j<w.length) :
    Machine.stream w p j=Machine.stream w q j := by
  induction w generalizing j with
  | nil => simp at l
  | cons r w ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ (by simpa using l)

private theorem command (n : Nat) (a c : Word) (b e : Bool) (k : Nat)
    (h : k/(8*(n+1))≠a.length) :
    future (program n (a++b::c)) k=future (program n (a++e::c)) k := by
  simp only [program,List.flatMap_append,List.flatMap_cons,←List.append_assoc]
  by_cases l : k<(program n a).length
  · simp only [future,List.append_assoc,Machine.stream_append]
    exact agree (program n a) _ _ k l
  have j : (program n a).length+8*(n+1)≤k := by
    rw [length] at l ⊢
    apply Nat.le_of_not_gt
    intro u
    unfold width at *
    apply h
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm];omega
    rw [Nat.succ_mul,Nat.mul_comm a.length]
    omega
  let r := k-((program n a).length+8*(n+1))
  have skip (g : Bool) :
      Machine.stream (program n a++copies n g) (future (program n c)) k=
        future (program n c) r := by
    have q := Machine.stream_after (program n a++copies n g) (future (program n c)) r
    rw [List.length_append,block,show r+((program n a).length+8*(n+1))=k by unfold r;omega] at q
    exact q
  unfold future
  rw [Machine.stream_append (_++_),Machine.stream_append (_++_)]
  exact (skip b).trans (skip e).symm

theorem localInput (n : Nat) (a c : Word) (b e : Bool) (i : Int)
    (h : address n (a++b::c).length i≠a.length) :
    (layout n).row (a++b::c) i=(layout n).row (a++e::c) i := by
  have eq : (a++e::c).length=(a++b::c).length := by simp
  by_cases u : i≤ -216*(width n (a++b::c).length:Int)
  · exact common n _ _ eq.symm i u
  rw [layout,carries _ _ _ (by simp only [prepare,length,eq];omega),
    carries _ _ _ (by simp only [prepare,length,eq];omega)]
  simp only [TritLatch.raw,prepare,length,eq,Machine.initial]
  split
  · have g := command n a c b e _ h
    unfold packet at g
    rw [show -(i-origin (width n (a++b::c).length))-1=
      origin (width n (a++b::c).length)-i-1 by omega]
    change (trit.command (future _ (_ / 326))).testBit _ =
      (trit.command (future _ (_ / 326))).testBit _
    rw [g]
  rfl

private theorem gap (l : List Nat) (n : Nat) (h : l.length<n) : ∃ i<n,i∉l := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    by_cases a : n∈l
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem a
      obtain ⟨i,b,f⟩ := ih (u++v) (by simp at h ⊢;omega)
      refine ⟨i,by omega,?_⟩
      simpa [show i≠n by omega] using f
    exact ⟨n,by omega,a⟩

theorem eventually (n : Nat) (bs : Word) :
    pulse.eventually ((layout n).row bs) ↔ bs.count false%2=0 := by
  constructor
  · rintro ⟨t,h⟩
    exact ((alarm n bs t).mp h).2.2
  exact fun a => ⟨date n bs.length,(alarm _ _ _).mpr ⟨Nat.le_refl _,by simp,a⟩⟩

theorem probes (n : Nat) (bs : Word) (sites : List Int) (l : sites.length<bs.length) :
    ∃ cs : Word,cs.length=bs.length ∧
      (∀ i∈sites,(layout n).row bs i=(layout n).row cs i) ∧
      (pulse.eventually ((layout n).row cs) ↔ ¬pulse.eventually ((layout n).row bs)) := by
  obtain ⟨j,a,g⟩ := gap (sites.map (address n bs.length)) bs.length (by simpa)
  let u := bs.take j
  let v := bs.drop (j+1)
  let b := bs[j]
  have e : bs=u++b::v := by
    rw [show b::v=bs.drop j from (List.drop_eq_getElem_cons a).symm]
    exact (List.take_append_drop j bs).symm
  refine ⟨u++(!b)::v,?_,?_,?_⟩
  · conv => rhs;rw [e]
    simp
  · intro i m
    have w : address n bs.length i≠u.length := by
      intro z
      rw [show u.length=j by simp [u,Nat.min_eq_left (Nat.le_of_lt a)]] at z
      exact g (List.mem_map.mpr ⟨i,m,z⟩)
    rw [e] at w ⊢
    exact localInput _ _ _ _ _ _ w
  rw [eventually,eventually,e,List.count_append,List.count_append]
  cases b <;> simp [List.count_cons] <;> omega

end Rule30.LampStop.Loom
