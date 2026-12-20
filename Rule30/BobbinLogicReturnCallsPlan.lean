import Rule30.BobbinLogicReturnCallsHalt

/-! Every finite tree of bit-dependent requests has a literal
implementation. No common length or shared script is required.
The calls give the order of execution, not the installer. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
open Drift (Sends)
set_option Elab.async false

inductive Plan where
  | done
  | ask (request : Bool → Option Call) (next : Bool → Plan)

namespace Plan

def next : Plan → Bool → Plan
  | .done,_ => .done
  | .ask _ k,b => k b

def request : Plan → Bool → Option Call
  | .done,_ => none
  | .ask f _,b => f b

def code (r : Bool) : Plan → Tape
  | .done => []
  | .ask f k => box r (fun b => attach r (f b) (code r (k b)))

theorem stored (r : Bool) (p : Plan) : Stored r (code r p) := by
  cases p
  · exact .nil _
  rw [code]
  exact box.stored _ _

theorem empty (r : Bool) (p : Plan) : code r p=[] ↔ p=.done := by
  cases p
  · exact iff_of_true rfl rfl
  rw [code]
  exact iff_of_false (box.nonempty r _) (by intro h;cases h)

theorem fires (r : Bool) (p : Plan) (b : Bool) :
    Sends (path ⟨r,b⟩) (code r p) (path ⟨r,b⟩)
      (attach r (p.request b) (code r (p.next b))) := by
  cases p with
  | done => exact Sends.empty _
  | ask f k =>
    rw [code]
    exact box.fires ⟨r,b⟩ (fun d => attach r (f d) (code r (k d)))

def actor (r : Bool) : Agent r Plan :=
  ⟨code r,next,request,stored r,fires r⟩

def depth : Plan → Nat
  | .done => 0
  | .ask _ k => max (depth (k false)) (depth (k true))+1

theorem bound (p : Plan) (b : Bool) :
    (p.next b).depth+(p.request b).elim 0 (fun _ => 1)≤p.depth := by
  cases p with
  | done => exact Nat.le_refl _
  | ask f k =>
    rw [next,request,depth]
    cases f b <;> cases b <;> simp only [Option.elim] <;> omega

end Plan

abbrev west := Plan.actor false
abbrev east := Plan.actor true

def remaining (s : Config Plan Plan) :=
  s.left.depth+s.right.depth+s.call.elim 0 (fun _ => 1)

theorem less {s : Config Plan Plan} (h : s.call≠none) :
    remaining (step west east s)<remaining s := by
  rcases s with ⟨r,_|⟨_|_,b⟩,p,q⟩
  · contradiction
  · change (p.next b).depth+q.depth+(p.request b).elim 0 (fun _ => 1)<p.depth+q.depth+1
    have := p.bound b
    omega
  change p.depth+(q.next b).depth+(q.request b).elim 0 (fun _ => 1)<p.depth+q.depth+1
  have := q.bound b
  omega

theorem finite (s : Config Plan Plan) :
    ∃n,n≤remaining s ∧ (run west east s n).call=none := by
  by_cases e : ∃n,n≤remaining s ∧ (run west east s n).call=none
  · exact e
  have k (n : Nat) (h : n≤remaining s) : n+remaining (run west east s n)≤remaining s := by
    induction n with
    | zero => exact Nat.zero_add _ ▸ Nat.le_refl _
    | succ n ih =>
      have a := ih (by omega)
      have b := less (s:=run west east s n) (fun v => e ⟨n,by omega,v⟩)
      rw [run]
      omega
  have g := k _ (Nat.le_refl _)
  have j := less (s:=run west east s (remaining s)) (fun v => e ⟨_,Nat.le_refl _,v⟩)
  omega

theorem ends (s : Config Plan Plan) :
    success west east s ↔ s.call=none ∧ s.left=.done ∧ s.right=.done := by
  exact and_congr_right fun _ => and_congr (Plan.empty ..) (Plan.empty ..)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls
