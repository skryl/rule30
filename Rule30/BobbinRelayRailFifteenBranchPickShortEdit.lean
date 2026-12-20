import Rule30.BobbinRelayRailFifteenBranchPickShortRun

/-!
The input operand of the short selector is one cell. Overwriting
it alone reroutes the counter and preserves every later operand.
A scheduled read detects the change at any counter height.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
open RingScan Carry Shadow.Control Counter
set_option Elab.async false

variable {x s : Tape} {n i : Nat} {a b : Bool}

theorem pin (e : drop x n=feed (single b) s) : x n=b := by
  have r : feed (single b) s 0=b := by cases b <;> rfl
  exact (congrFun e 0).trans r

theorem wireOne (e : drop x n=feed (single b) s) (v : Bool) :
    drop (replace x n v) n=feed (single v) s := by
  have d (b v : Bool) (j : Fin 19) :
      0<j.val → single b j.val=single v j.val := by decide +revert +kernel
  funext j
  rw [drop,replace,show x (n+j)=_ from congrFun e j]
  by_cases r : j=0
  · subst j;rw [if_pos (Nat.add_zero n)];cases v <;> rfl
  rw [if_neg (by omega),feed,feed,Rec.concat,Rec.concat]
  split
  · exact d b v ⟨j,by assumption⟩ (show 0<j by omega)
  rfl

theorem forced (h : At x n (incoming false i))
    (e : drop x n=feed (single b) s) (v : Bool) :
    Loaded (passes (replace x n v) 61) (n+516) (i+v.toNat) s :=
  loaded ((unchanged x n v _).trans h) (wireOne e v)

theorem xorForced (h : At x n (lamp a::line i))
    (e : drop x n=feed (single b) s) (v : Bool) :
    Loaded (passes (replace x n v) 61) (n+516) (i+(a ^^ v).toNat) s :=
  xorGate ((unchanged x n v _).trans h) (wireOne e v)

theorem result (r : Loaded (passes x 61) (n+516) (i+b.toNat) s) :
    passes x (61+(15*i+1)) (n+515)=b := by
  have t := Fifteen.read (n:=n+515) r.value (j:=i) (by omega)
  rw [passes_add,t]
  cases b <;> simp

theorem contact (h : At x n (incoming false i)) (e : drop x n=feed (single b) s) :
    x n=b ∧ passes x (61+(15*i+1)) (n+515)=b ∧
      ∀ v,passes (replace x n v) (61+(15*i+1)) (n+515)=v :=
  ⟨pin e,result (loaded h e),fun v => result (forced h e v)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short
