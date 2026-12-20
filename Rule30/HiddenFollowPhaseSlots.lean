import Rule30.HiddenFollowPhaseInput

/-!
One fixed 2031-cell slot per input bit. The phase depends only on
position. Its cell 360 places west of the upper boundary differs
for the two encodings at every possible clock phase.
-/
namespace Rule30.HiddenFollow.Phase
open HiddenTile

def slot (v : Bool) (p : Nat) := 2^(span (!v))*body v p+body (!v) (p+13)
def bias (p : Nat) := (0x196a5a515 : Nat).testBit (p%34)

set_option maxRecDepth 4096
set_option exponentiation.threshold 1400

set_option maxHeartbeats 3000000 in
theorem bit_check : ∀ v, ∀ p : Fin 34,
    (slot v p.val).testBit 1671=(v ^^ bias p.val) := by decide +kernel

theorem bit (v : Bool) (p : Nat) : (slot v p).testBit 1671=(v ^^ bias p) := by
  have z := bit_check v ⟨p%34,by omega⟩
  dsimp only [slot,body,bias] at z ⊢
  rwa [Nat.mod_mod,show (p%34+13)%34=(p+13)%34 by omega] at z

variable {x : Row} {j : Int} {p : Nat} {v : Bool} {u r : List Bool}

theorem Cold.slot (h : Cold x j p (v::(!v)::r)) :
    Strip x (j-2031) 2031 (Phase.slot v p) ∧
    Cold x (j-2031) (p+26) r := by
  rw [Cold,Cold] at h
  have z := Pace.join h.2.1 h.1 (parts (!v) (p+13)).1
  have w : span (!v)+span v=2031 := by cases v <;> decide
  have e : j-↑(span v)-↑(span (!v))=j-2031 := by omega
  rw [e,w] at z
  rw [e] at h
  exact ⟨z,h.2.2⟩

theorem Cold.skip (h : Cold x j p (u++r)) :
    Cold x (j-↑(distance u)) (p+13*u.length) r := by
  induction u generalizing j p with
  | nil => simpa [distance] using h
  | cons b u ih =>
    rw [List.cons_append,Cold] at h
    rw [distance,List.length_cons,show j-↑(span b+distance u)=j-↑(span b)-↑(distance u) by omega,
      show p+13*(u.length+1)=p+13+13*u.length by omega]
    exact ih h.2

theorem compile_append (u r : List (Bool × Bool)) :
    compile (u++r)=compile u++compile r := by
  induction u with
  | nil => rfl
  | cons z u ih =>
    cases z
    rw [List.cons_append,compile,compile,ih,List.append_assoc]

theorem slots {u r : List (Bool × Bool)} {a b : Bool}
    (h : Installed x j (u++(a,b)::r)) :
    let m := j-5736*↑u.length
    let p := 18+78*u.length
    Strip x (m-2031) 2031 (slot (!a) p) ∧
    Strip x (m-4062) 2031 (slot b (p+26)) := by
  have f := h.2
  rw [compile_append] at f
  have e := f.skip
  rw [(total u).1,(total u).2.1,show (↑(5736*u.length:Nat):Int)=5736*↑u.length by omega,
    show 18+13*(6*u.length)=18+78*u.length by omega,compile,record] at e
  simp only [List.cons_append,List.nil_append] at e
  have d (p : Nat) (m : Int) (v : List Bool) (q : Cold x m p ((!a)::a::v)) :
      Strip x (m-2031) 2031 (slot (!a) p) ∧ Cold x (m-2031) (p+26) v := by
    apply Cold.slot
    simpa using q
  obtain ⟨s,t⟩ := d _ _ _ e
  refine ⟨s,?_⟩
  have z := t.slot.1
  rw [show j-5736*(u.length:Int)-2031-2031=j-5736*↑u.length-4062 by omega] at z
  exact z

theorem pins {u r : List (Bool × Bool)} {a b : Bool}
    (h : Installed x j (u++(a,b)::r)) :
    let m := j-5736*↑u.length
    let p := 18+78*u.length
    x (m-360)=(!a ^^ bias p) ∧ x (m-2391)=(b ^^ bias (p+26)) := by
  obtain ⟨s,t⟩ := slots h
  have y := s 1671 (by decide)
  have z := t 1671 (by decide)
  rw [bit,show j-5736*(u.length:Int)-2031+↑(1671:Nat)=j-5736*↑u.length-360 by omega] at y
  rw [bit,show j-5736*(u.length:Int)-4062+↑(1671:Nat)=j-5736*↑u.length-2391 by omega] at z
  exact ⟨y,z⟩

end Rule30.HiddenFollow.Phase
