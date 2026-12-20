import Rule30.LampStopShuttleLate

/-!
Changing one input letter can only change its own eight initial
packets. No fewer than L initial probes determine the alarm for
even one word of length L, even with arbitrary collective decoding.
-/
namespace Rule30.LampStop.Shuttle
open Packet TritLatch TrackSpool
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2600000

def owner (l : Nat) (i : Int) := Loom.packet (width l) i/8/2-1

private theorem same (w : Commands) (p q : Nat → Fin 3) (j : Nat) (l : j<w.length) :
    Machine.stream w p j=Machine.stream w q j := by
  induction w generalizing j with
  | nil => simp at l
  | cons r w ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih _ (by simpa using l)

theorem skip (u v : Commands) (k : Nat)
    (h : k<(u.length) ∨ u.length+8≤k) (a b : Bool) :
    future (u++instruction a++v) k=future (u++instruction b++v) k := by
  rcases h with l|l
  · simp only [future,List.append_assoc,Machine.stream_append]
    exact same u _ _ k l
  let r := k-(u.length+8)
  have e (c : Bool) : Machine.stream (u++instruction c) (future v) k=future v r := by
    have t := Machine.stream_after (u++instruction c) (future v) r
    rw [List.length_append,size,show r+(u.length+8)=k by unfold r;omega] at t
    exact t
  unfold future
  rw [Machine.stream_append (_++_),Machine.stream_append (_++_)]
  exact (e a).trans (e b).symm

def rest (z : Word) := script (z.flatMap (fun b => [true,b])) ++ [0]
def lead (a : Word) := script (stream a) ++ instruction true

theorem factor (a c : Word) (b : Bool) :
    commands (a++b::c)=lead a++instruction b++rest c := by
  simp only [commands,script,stream,List.flatMap_append,List.flatMap_cons,
    List.cons_append,lead,rest,List.append_assoc,List.flatMap_nil,List.nil_append]

/-- The locality proof allows any continuation that is common to the
two inputs. Its length and the register can be arbitrary. -/
theorem localFor (f : Loader) (a c : Word) (b e : Bool) (i : Int) (m : Nat)
    (v : Commands) (s : Fin 3) (len : ∀ y,(f (a++y::c)).2.length=m)
    (head : ∀ y,(f (a++y::c)).1=s)
    (rest : ∀ y,(f (a++y::c)).2=lead a++instruction y++v)
    (h : Loom.packet m i/8/2-1≠a.length) :
    (encoding f).row (a++b::c) i=(encoding f).row (a++e::c) i := by
  by_cases u : i≤ -216*(m:Int)
  · exact independent _ _ _ _ ((len b).trans (len e).symm) i (by rwa [len])
  rw [carries _ _ _ (by rw [len];omega),carries _ _ _ (by rw [len];omega)]
  simp only [TritLatch.raw,len,head,Machine.initial]
  split
  · let k := Loom.packet m i
    have l : k<(lead a).length ∨ (lead a).length+8≤k := by
      rw [lead,List.length_append,extent,length,size]
      change k/8/2-1≠a.length at h
      omega
    have g := skip _ v k l b e
    unfold k Loom.packet at g
    rw [show -(i-origin m)-1=origin m-i-1 by omega]
    change (trit.command (future _ (_ / 326))).testBit _ =
      (trit.command (future _ (_ / 326))).testBit _
    rw [rest,rest,g]
  rfl

theorem localInput (a c : Word) (b e : Bool) (i : Int)
    (h : owner (a++b::c).length i≠a.length) :
    code.row (a++b::c) i=code.row (a++e::c) i := by
  exact localFor loader a c b e i (width (a++b::c).length) (rest c) (stateBit true)
    (fun y => by simp [loader,full]) (fun _ => rfl) (factor a c) h

private theorem missing (l : List Nat) (n : Nat) (h : l.length<n) : ∃ i<n,i∉l := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    by_cases a : n∈l
    · obtain ⟨u,v,rfl⟩ := List.append_of_mem a
      obtain ⟨i,b,f⟩ := ih (u++v) (by simp at h ⊢;omega)
      refine ⟨i,by omega,?_⟩
      simpa [show i≠n by omega] using f
    exact ⟨n,by omega,a⟩

theorem probesFor (board : Encoding) (index : Nat → Int → Nat)
    (localAt : ∀(a c : Word) (b e : Bool) (i : Int),index (a++b::c).length i≠a.length →
      board.row (a++b::c) i=board.row (a++e::c) i)
    (reports : ∀bs,pulse.eventually (board.row bs) ↔ Halts CTS.next CTS.halted (source bs))
    (bs : Word) (sites : List Int) (l : sites.length<bs.length) :
    ∃ cs : Word,cs.length=bs.length ∧
      (∀ i∈sites,board.row bs i=board.row cs i) ∧
      (pulse.eventually (board.row cs) ↔ ¬pulse.eventually (board.row bs)) := by
  obtain ⟨j,a,g⟩ := missing (sites.map (index bs.length)) bs.length (by simpa)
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
    have w : index bs.length i≠u.length := by
      intro z
      rw [show u.length=j by simp [u,Nat.min_eq_left (Nat.le_of_lt a)]] at z
      exact g (List.mem_map.mpr ⟨i,m,z⟩)
    rw [e] at w ⊢
    exact localAt _ _ _ _ _ w
  rw [reports,reports,halts,halts,e,List.count_append,List.count_append]
  cases b <;> simp [List.count_cons] <;> omega

theorem probes (bs : Word) (sites : List Int) (l : sites.length<bs.length) :
    ∃ cs : Word,cs.length=bs.length ∧
      (∀ i∈sites,code.row bs i=code.row cs i) ∧
      (pulse.eventually (code.row cs) ↔ ¬pulse.eventually (code.row bs)) :=
  probesFor code owner localInput detects bs sites l

end Rule30.LampStop.Shuttle
