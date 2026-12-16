import Rule30.DoubleRelayBobbinTrackZero

/-! A distinct Track return through the even-length true phase.
The substitution is used on every sweep of this loop. There is
a recurrent program at every length of at least two. -/
namespace Rule30.Coupler.Return
open HiddenTile.Ivy.Fifo (Word line)
open DoubleRelay.Bobbin
open Weave (Machine Stops)
open Track (machine thin)
set_option maxHeartbeats 470000
set_option exponentiation.threshold 640
set_option maxRecDepth 10000
set_option Elab.async false

def ring (P : Word) (q : Nat) := P++List.replicate q false
def Shape (P : Word) (q : Nat) := P.length=q+2 ∧
  ∀ i,i<q+1 → (ring P q)[2*i+1]?=some (decide (i=0))
def plain (q : Nat) : Word := false::true::List.replicate q false
def mark (b : Bool) (q : Nat) := b::List.replicate q false
def length (q h : Nat) := 2^h*(4*q+3)
def tap (i h : Nat) := 2^h*(4*i+2)
def Reads (w : Word) (q h : Nat) (b : Bool) := w.length=length q h ∧
  ∀ i,i<q+1 → w[tap i h]?=some (if i=0 then b else false)

variable {P w : Word} {q h : Nat} {b : Bool}

theorem available (q : Nat) : Shape (plain q) q := by
  constructor
  · simp [plain]
  intro i l
  cases i with
  | zero => rfl
  | succ i =>
    rw [ring,plain,List.cons_append,List.cons_append,
      show 2*(i+1)+1=2*i+1+1+1 by omega,List.getElem?_cons_succ,List.getElem?_cons_succ]
    by_cases y : 2*i+1<q
    · rw [List.getElem?_append_left (by rw [List.length_replicate];omega)]
      simp [List.getElem?_replicate,y]
    rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
      List.length_replicate]
    simp [List.getElem?_replicate,show 2*i+1-q<q by omega]

def seed (q h : Nat) (b : Bool) : Word :=
  List.ofFn (fun i : Fin (length q h) => decide (i.val=tap 0 h) && b)

theorem choice (q h : Nat) (b : Bool) : Reads (seed q h b) q h b := by
  refine ⟨List.length_ofFn,?_⟩
  intro i l
  have r : tap i h<length q h := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.two_pow_pos _)
  have e : tap i h=tap 0 h ↔ i=0 := by
    constructor
    · intro y
      have z := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos h) y
      omega
    rintro rfl;rfl
  rw [seed,List.getElem?_eq_getElem (by rw [List.length_ofFn];exact r),List.getElem_ofFn]
  by_cases u : i=0 <;> simp [e,u]

theorem thinAt {v : Word} (l : v.length=2*q+2)
    (f : ∀ i,i<q+1 → v[2*i+1]?=some (if i=0 then b else false)) :
    thin v.tail=mark b q := by
  apply List.ext_getElem?
  intro i
  by_cases a : i<q+1
  · rw [Track.thin_tail,f i a]
    cases i with
    | zero => rfl
    | succ j =>
      rw [mark,List.getElem?_cons_succ]
      simp [List.getElem?_replicate,show j<q by omega]
  rw [List.getElem?_eq_none (by rw [Track.thin_length,List.length_tail,l];omega),
    List.getElem?_eq_none (by rw [mark,List.length_cons,List.length_replicate];omega)]

theorem feed (P : Word) (b : Bool) (q : Nat) :
    (mark b q).flatMap (Track.emit P)=Track.emit P b++List.replicate q false := by
  rw [mark,List.flatMap_cons,Track.emit_zeros]

theorem returns (g : Shape P q) :
    (machine P).turn (true,ring P q)=(true,ring P q) := by
  have l : (ring P q).length=2*q+2 := by
    rw [ring,List.length_append,List.length_replicate,g.1];omega
  have f : thin (ring P q).tail=mark true q := by
    apply thinAt l
    intro i a
    rw [g.2 i a]
    by_cases u : i=0 <;> simp [u]
  rw [Track.substitute,f,feed,l,show (2*q+2)%2=0 by omega]
  rfl

theorem forever (g : Shape P q) (n : Nat) :
    (machine P).state (true,ring P q) n=(true,ring P q) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Machine.state,ih,returns g]

theorem cycles (g : Shape P q) :
    ¬Stops (machine P).compile (true,ring P q) := by
  rw [Machine.terminal]
  rintro ⟨k,e⟩
  rw [forever g] at e
  have u := congrArg List.length e
  change (ring P q).length=0 at u
  rw [ring,List.length_append,g.1] at u
  omega

end Rule30.Coupler.Return
