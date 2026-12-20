import Rule30.BobbinRelayRailHistory

/-!
For any number of entries the raw payloads can carry an arbitrary
binary pair sequence. The finite difference encoding is independent
of the initial accumulator pair and the common exterior.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
open RingScan
set_option Elab.async false

def mix (p q : Pair) : Pair := (p.1 ^^ q.1,p.2 ^^ q.2)

def patch (s : Nat → Pair) (b : Bool) (L : Nat) : Frames := fun j =>
  if j<L then
    let p := mix (if j=0 then (false,false) else s (j-1)) (s j)
    (p.1,p.2,b)
  else (false,false,b)

theorem sameOp (s : Nat → Pair) (b : Bool) (L j : Nat) : op (patch s b L j)=b := by
  rw [patch];split <;> rfl

theorem sameRay (s t : Nat → Pair) (b : Bool) (L N j : Nat) :
    ray (patch s b L) j=ray (patch t b N) j := by
  rw [ray,ray,sameOp,sameOp]

theorem difference (p q r : Pair) :
    mix (mix p q) (mix q r)=mix p r := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  rcases r with ⟨e,f⟩
  decide +revert +kernel

theorem arbitrary (s : Nat → Pair) (b : Bool) (p : Pair) {L j : Nat} (l : j<L) :
    sum p (patch s b L) (j+1)=mix p (s j) := by
  induction j with
  | zero =>
    rw [sum,sum]
    have g : patch s b L 0=((s 0).1,(s 0).2,b) := by
      simp [patch,l,mix]
    rw [g];rfl
  | succ j ih =>
    rw [sum,ih (by omega)]
    have g : patch s b L (j+1)=
        ((mix (s j) (s (j+1))).1,(mix (s j) (s (j+1))).2,b) := by
      simp [patch,l]
    rw [g]
    exact difference _ _ _

theorem capacity (s : Nat → Pair) (b : Bool) (p : Pair) {L N j : Nat}
    (l : j<L) (n : L≤N) :
    let f := patch s b L
    cells (source p f) (pop N j) (pop N j) (ray f j)=
      ((mix p (s j)).1,(mix p (s j)).2,b) := by
  dsimp only
  rw [replay _ _ (by omega),record,arbitrary _ _ _ l,sameOp]

theorem blankTail (b : Bool) :
    ∃ i k, 0<k ∧ ∀ (L : Nat) (s : Nat → Pair) (p : Pair),
      Repeats (seed (encode p) (program (patch s b L))) (i+588*L) k ∧
      ∀ n, 36+588*L≤n → seed (encode p) (program (patch s b L)) n=
        seed (encode (false,false)) (program (fun _ => (false,false,b))) n := by
  let g : Frames := fun _ => (false,false,b)
  obtain ⟨i,k,hk,h⟩ := exterior (f:=g) (j:=0) (k:=1) (by decide) (fun _ => rfl)
  refine ⟨36+i,k,hk,fun L s p => ?_⟩
  have eq (j : Nat) (l : L≤j) : patch s b L j=g j := by rw [patch,if_neg (by omega)]
  have e := common eq p (false,false)
  refine ⟨fun n hn => ?_,e⟩
  rw [e _ (by omega),e _ (by omega),h _ _ (by omega)]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Stack
