import Rule30.TrackSpoolDuoPathChunks

/-! Before the separator slot the release carry is zero.
After it the carry is exactly the terminal bit. Inside the
separator slot we use the ordinary local mask including any
extra token introduced by a zero branch. -/
namespace Rule30.TrackSpool.Duo.Twins.Path
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {n : Nat} (p : Program (Fin n)) {v : Layout n} {b g : Bool}

theorem passAppend (m : Mode) (q : Bool) (u v : Tape n) :
    pass p m q (u++v)=pass p m q u ++ pass p m (carry (Twin.controller p) q u) v :=
  walkAppend _ _ _ _ _

theorem sendFlatSide (g : Bool) (s : Side b v) (e : Quiet p (flat v)) :
    flat (send p g v)=pass p ⟨.broadcast,g⟩ (b && g) (flat v) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨j,t⟩ := a
    have k : j=b := (sideCons.mp s).1
    subst j
    rw [flatCons,quietAppend] at e
    rw [send,List.map_cons,release,←send,flatCons,flatCons,passAppend,idle p _ e.1,
      ih (sideCons.mp s).2 e.2]

theorem sendFlat (h : Valid v) (e : Aligned (Twin.controller p) .broadcast (flat v))
    (z : carry (Twin.controller p) false (flat v)=g) :
    flat (send p g v)=pass p ⟨.broadcast,g⟩ false (flat v) := by
  obtain ⟨l,r,t,rfl,a,b,c,d⟩ := h
  rw [flatAppend,flatCons] at e z ⊢
  have q := silent p (v:=flat l) (fun j x m => e j x (List.mem_append_left _ m)) c
  have k := silent p (v:=flat r)
    (fun j x m => e j x (List.mem_append_right _ (List.mem_append_right _ m))) d
  rw [carryAppend,idle p _ q,carryAppend,idle p _ k] at z
  rw [send,List.map_append,List.map_cons,release,←send,←send,flatAppend,flatCons,
    sendFlatSide p g a q,sendFlatSide p g b k,passAppend,idle p _ q,passAppend,z]
  simp

def prep (q : Fin n) : Mode := ⟨Twin.mode (p q),false⟩
def checkpoint (q : Fin n) := flow p (prep p q) false
def operation (q : Fin n) (g : Bool) (v : Layout n) :=
  let t := checkpoint p q v
  if Twin.mode (p q)=.prefix then send p g t else t

theorem validOp (q : Fin n) (g : Bool) (h : Valid v) : Valid (operation p q g v) := by
  have k := flowValid p (prep p q) false h
  rw [operation]
  split
  · exact sendValid p g k
  exact k

theorem localPrep (q : Fin n) (t : Tape n) (g r : Bool) :
    pass p ⟨Twin.mode (p q),g⟩ r t=pass p (prep p q) r t := by
  induction t generalizing r with
  | nil => rfl
  | cons b t ih =>
    have e : table p ⟨Twin.mode (p q),g⟩ r b=table p (prep p q) r b := by
      unfold table expandAt prep lane
      cases p q <;> rfl
    rw [pass,walk,e]
    exact congrArg (fun v => _ ++ v) (ih _)

end Rule30.TrackSpool.Duo.Twins.Path
