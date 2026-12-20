import Rule30.LampStopBorrowTripleChain
import Rule30.LampStopBorrowTripleOutlet

/-!
Every finite chain can hand its result to any prescribed infinite
continuation. The installer depends on the instruction list and the
requested future digits. The starting control bit is independent.
-/
namespace Rule30.LampStop.Borrow.Triple.Chain
open Diagonal (Digit send)
open Diagonal.Packets (readAt)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
open Diagonal (Tape)

theorem pack_join (s : List Digit) (u : Tape) (n : Nat) :
    pack (join s u) (s.length+n)=s++pack u n := by
  apply List.ext_getElem
  · simp
  intro i a b
  rw [pack_get,join]
  split
  next l => rw [List.getElem_append_left l]
  next l => rw [List.getElem_append_right (by omega),pack_get]

def Job.attach : Job → Tape → Tape
  | .scalar a,u => join a.code u
  | .word s m w,u => join s.code (join (program w ++ m.suffix) (weave m.pad u))

def attach : List Job → Tape → Tape
  | [],u => u
  | a::p,u => a.attach (attach p u)

theorem Job.finite_input (a : Job) (u : Tape) (n : Nat) :
    pack (a.attach u) (a.cost+n)=a.emit (pack u n) := by
  cases a with
  | scalar b =>
    have e : b.code.length=b.ticks := by simpa [Script.ticks] using Script.size [b]
    rw [cost,attach,←e,pack_join,emit]
  | word s m w =>
    have e : (Job.word s m w).cost+n=s.code.length+((program w++m.suffix).length+n) := by
      rw [cost,start_length,List.length_append,program_length];omega
    rw [e,attach,pack_join,pack_join,weave_prefix,emit,Mode.code,Mode.more,List.append_assoc]

theorem finite_input (p : List Job) (u : Tape) (n : Nat) :
    pack (attach p u) (width p+n)=code p (pack u n) := by
  induction p with
  | nil => simp [attach,width,code]
  | cons a p ih =>
    have e : width (a::p)+n=a.cost+(width p+n) := by simp [width,Nat.add_assoc]
    rw [e,attach,Job.finite_input,ih,code]

def supply (j : Int) (x : Row) (c : Bool) (p : List Job) (u : Tape) : Row := fun i =>
  if i<j then Drum.western j (attach p u) i else
  if i=j then false else if i=j+1 then c else x i

theorem initial (j : Int) (x : Row) (c : Bool) (p : List Job) (u : Tape) (t : Nat) :
    readAt (supply j x c p u) (j-1) t=attach p u t := by
  have e (i : Int) (l : i+t<j) :
      run (supply j x c p u) t i=run (Drum.western j (attach p u)) t i := by
    apply light_cone
    intro k _ b
    rw [supply,if_pos (by omega)]
  rw [←Drum.west_read j (attach p u),readAt,readAt,e _ (by omega),e _ (by omega)]

theorem prepared (j : Int) (x : Row) (c : Bool) (p : List Job) (u : Tape) (n : Nat) :
    Port (supply j x c p u) j c (code p (pack u n)) := by
  refine ⟨?_,?_⟩
  · rw [←finite_input]
    intro i l
    rw [Nat.zero_add,initial,pack_get]
  simp [supply,run,readAt,show ¬j+1<j by omega,show j+1≠j by omega]

theorem delivery (j : Int) (x : Row) (c : Bool) (p : List Job) (u : Tape) :
    let y := supply j x c p u
    (∀n,readAt y (j+drift p-1) (ticks p+n)=u n) ∧
      readAt y (j+drift p+1) (ticks p)=(false,eval c p) := by
  constructor
  · intro n
    have e := (step (prepared j x c p u (n+1))).data n (by simp)
    rw [seam,Nat.zero_add,show j+drift p-↑(ticks p)-1=j+drift p-1-↑(ticks p) by omega,
      later,pack_get] at e
    exact e
  · have e := (step (prepared j x c p u 0)).live
    rw [seam,show j+drift p-↑(ticks p)+1=j+drift p+1-↑(ticks p) by omega,later,Nat.add_zero] at e
    exact e

theorem toggle (j : Int) (x : Row) (c : Bool) (p : List Job) (u : Tape) (b : Bool) :
    put (supply j x c p u) (j+1) b=supply j x b p u := by
  funext i
  by_cases h : i=j+1
  · subst i;simp [supply,put,show ¬j+1<j by omega,show j+1≠j by omega]
  simp [supply,put,h]

end Rule30.LampStop.Borrow.Triple.Chain
