import Rule30.TrackFlagShiftClock

/-! Store a read-only appendant by its phase and offset. One lookup
returns the next octal digit. The control never stores a literal
rule, word, candidate or partial history. -/
namespace Rule30.TrackFlag.Slate.Registers
open Rotor.Front.Pair.Compass
open Queue (body)
open Pulse (Word)
open TrackPairRead (rotate)
open TrackPairRead.Wide (longest ruleLength)
set_option Elab.async false
set_option maxHeartbeats 2400000

structure Core (p : CTS.Program) where
  phase : Fin p.size
  source : Fin p.size
  offset : Fin (longest p+1)
  ok : Bool

variable {p : CTS.Program}

def origin (p : CTS.Program) : Core p :=
  ⟨⟨0,p.positive⟩,⟨0,p.positive⟩,⟨longest p,Nat.lt_succ_self _⟩,true⟩

def done (r : Core p) := r.ok && decide ((p.rules r.source).length≤r.offset.val)

def launch (r : Core p) (head : Nat) : Core p :=
  let next := if head=0 then r.phase else rotate (p:=p) r.phase
  let pos := if head=6 then 0 else longest p
  ⟨next,r.phase,⟨pos,by unfold pos;split <;> omega⟩,done r⟩

def digit (r : Core p) :=
  match (p.rules r.source)[r.offset.val]? with
  | none => 0
  | some b => 4+2*b.toNat

def consume (r : Core p) (x y : Nat) : Core p :=
  let b := if x=0 then digit r else x
  let j := if x=0 then min (longest p) (r.offset.val+1) else r.offset.val
  ⟨r.phase,r.source,⟨j,by unfold j;split <;> omega⟩,r.ok && decide (y=b)⟩

def suffix (r : Core p) : Word := (p.rules r.source).drop r.offset.val

def project (r : Core p) : State p :=
  ⟨r.phase,⟨body (suffix r),fits.mpr (by
    have a := ruleLength p r.source
    rw [suffix,List.length_drop]
    omega)⟩,r.ok⟩

theorem idle (p : CTS.Program) : project (origin p)=init p := by
  simp only [project,origin,suffix,List.drop_eq_nil_of_le (ruleLength p _),body,init]

theorem closed (r : Core p) : done r=decide (clean (project r)) := by
  have h : ∀w : Word,body w=0 ↔ w=[] := by
    intro w
    exact ⟨fun g => TrackPairRead.digit _ _ g,fun g => by rw [g];rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [done,clean,project,Bool.and_eq_true,decide_eq_true_eq,h,suffix,List.drop_eq_nil_iff]

theorem launched (r : Core p) (a : Nat) : project (launch r a)=start (project r) a := by
  have d := closed r
  by_cases b : a=6 <;>
    simp only [project,launch,start,suffix,b,if_true,if_false,d,List.drop_zero,
      List.drop_eq_nil_of_le (ruleLength p _),body]

theorem first (r : Core p) : digit r=body (suffix r)%8 := by
  rw [digit,←List.head?_drop]
  change (match (suffix r).head? with | none => 0 | some b => 4+2*b.toNat)=_
  cases suffix r with
  | nil => rfl
  | cons b v => cases b <;> simp [body] <;> omega

theorem remaining (r : Core p) :
    body ((p.rules r.source).drop (min (longest p) (r.offset.val+1)))=body (suffix r)/8 := by
  have c : (p.rules r.source).drop (min (longest p) (r.offset.val+1))=(suffix r).tail := by
    rw [suffix,List.tail_drop]
    by_cases v : r.offset.val+1≤longest p
    · rw [Nat.min_eq_right v]
    have j := ruleLength p r.source
    rw [Nat.min_eq_left (by omega),List.drop_eq_nil_of_le j,List.drop_eq_nil_of_le (by omega)]
  rw [c]
  cases suffix r with
  | nil => rfl
  | cons b w => cases b <;> simp [body] <;> omega

theorem consumed (r : Core p) (x y : Nat) : project (consume r x y)=take (project r) x y := by
  have a := first r
  have d := remaining r
  unfold suffix at a d
  by_cases h : x=0 <;> simp only [consume,take,project,suffix,h,if_true,if_false,a,d]

end Rule30.TrackFlag.Slate.Registers
