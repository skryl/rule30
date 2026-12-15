import Rule30.DoublePortLoad

/-!
Every signed starting pair is at most 63 commands beyond a state
with A=0 and B divisible by four. Store that aligned pair in two
self-delimiting signed fields. The 30-ray code of the aligned pair
only depends on the low two bits of C.
-/
namespace Rule30.Double.Depth.Signed
open Rotor.Front.Pair.Compass
open Mask (Table)
open Four.Signed (bits value)

def back (m : Table) (s : State) := age m 0 s

def anchor (m : Table) (s : State) := Mask.atTime m s (-↑(back m s))

theorem back_short (m : Table) (s : State) : back m s<64 := (range m 0 s).2

theorem forward (m : Table) (s : State) :
    Mask.atTime m (anchor m s) (back m s)=s := by
  rw [anchor,Mask.atTime_add,show -(↑(back m s):Int)+↑(back m s)=0 by omega,Mask.atTime_zero]

private theorem congr_at (m : Table) {s r : State} (h : residue 0 s=residue 0 r)
    (t : Int) : residue 0 (Mask.atTime m s t)=residue 0 (Mask.atTime m r t) := by
  have e : residue 0 (Mask.atTime m s t)=residue 0 (Mask.atTime m s ↑(t%64).toNat) := by
    have u := residue_blocks m s 0 ↑(t%64).toNat (t/64)
    rw [show (↑(t%64).toNat:Int)+↑(64*2^0:Nat)*(t/64)=t by omega] at u
    exact u
  have u := residue_blocks m r 0 ↑(t%64).toNat (t/64)
  rw [show (↑(t%64).toNat:Int)+↑(64*2^0:Nat)*(t/64)=t by omega] at u
  rw [e,u,residue_congr m h]

def low (m : Table) (s : State) := initialC m 0 s

private theorem anchor_residue (m : Table) (s : State) :
    residue 0 (start (low m s))=residue 0 (anchor m s) := by
  have h := congr_at m (coordinates m 0 s) (-↑(back m s))
  rw [Mask.atTime_add,show (↑(age m 0 s):Int)+ -↑(back m s)=0 by unfold back;omega,
    Mask.atTime_zero] at h
  exact h

theorem anchor_ok (m : Table) (s : State) :
    (anchor m s).a=0 ∧ (anchor m s).b%4=0 := by
  have h := anchor_residue m s
  exact ⟨(congrArg State.a h).symm,(congrArg State.b h).symm⟩

theorem anchor_code (m : Table) (s : State) :
    Wide.code m (start (low m s))=Wide.code m (anchor m s) := by
  have h := anchor_residue m s
  have a := congrArg State.a h
  exact Wide.same_residues.mpr ⟨a,congrArg State.b h,congrArg State.c h⟩

private def scalar (x : Int) := if x=0 then [] else bits x

private theorem scalar_ok (x : Int) : value (scalar x)=x := by
  unfold scalar
  split
  · rename_i h;subst x;rfl
  exact value.bits _

private def field : List Bool → List Bool → List Bool
  | [], v => false::v
  | a::w, v => true::a::field w v

private def takeField : List Bool → List Bool × List Bool
  | true::a::w =>
    let p := takeField w
    (a::p.1,p.2)
  | false::v => ([],v)
  | _ => ([],[])

private theorem take_field (u v : List Bool) : takeField (field u v)=(u,v) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [field,takeField,ih]

/-- The first bit chooses the default mask or a literal 16-bit mask. -/
def payload (m : Table) (s : State) :=
  let rest := field (scalar (s.b/4)) (field (scalar s.c) [])
  if ∀ i, m i=Mask.base i then false::rest else true::(List.ofFn m ++ rest)

private def body (w : List Bool) : State :=
  let b := takeField w
  let c := takeField b.2
  ⟨0,4*value b.1,value c.1⟩

def parse : List Bool → Table × State
  | false::w => (Mask.base,body w)
  | true::w => (readTable w,body (w.drop 16))
  | [] => (Mask.base,start 0)

private theorem field_append (u v w : List Bool) :
    field u v ++ w=field u (v++w) := by
  induction u with
  | nil => rfl
  | cons a u ih => rw [field,List.cons_append,List.cons_append,ih,field]

theorem parse_payload_append (m : Table) (s : State) (a : s.a=0) (b : s.b%4=0)
    (w : List Bool) : parse (payload m s++w)=(m,s) := by
  let v := field (scalar (s.b/4)) (field (scalar s.c) w)
  have e : body v=s := by
    simp only [body,v,take_field,scalar_ok,show 4*(s.b/4)=s.b by omega,← a]
  rw [payload]
  split
  · rename_i h
    rw [List.cons_append,field_append,field_append,List.nil_append]
    exact Prod.ext (funext h).symm e
  rw [List.cons_append,List.append_assoc,field_append,field_append,List.nil_append]
  have r : readTable (List.ofFn m++v)=m := by
    funext i
    have h : i.val<(List.ofFn m).length := by rw [List.length_ofFn];exact i.isLt
    rw [readTable,List.getElem?_append_left h,List.getElem?_eq_getElem h,List.getElem_ofFn]
    rfl
  change (readTable (List.ofFn m++v),body ((List.ofFn m++v).drop 16))=(m,s)
  rw [r,List.drop_left' List.length_ofFn,e]

theorem parse_payload (m : Table) (s : State) (a : s.a=0) (b : s.b%4=0) :
    parse (payload m s)=(m,s) := by
  simpa using parse_payload_append m s a b []

end Rule30.Double.Depth.Signed
