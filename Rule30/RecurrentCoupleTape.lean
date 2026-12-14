import Rule30.RecurrentCoupleArray

/-!
A string, a unique marker and an unbounded supply of new zero and
padding pairs. Every stored letter participates in a physical zero
test at every later checkpoint. The gate at the latest pair controls
both cells allocated next.
-/
namespace Rule30.Recurrent.Couple

def clock (n r : Nat) := timeAt n r
def gateSite (n r : Nat) := early (2*n+r) + displacement n
def tableAt (n : Nat) (d : Nat → Pair) (v : Nat → Bool) (r : Nat) :=
  Ruler.frame (array n d v) (timeAt n r)

theorem controls (n : Nat) (d : Nat → Pair) (v : Nat → Bool) (r : Nat) :
    let k := 2*n+r
    let y := tableAt n d v r
    let a := Ruler.frame y (24-stage (route k)) (gateSite n r)
    a = law (pair y (spot n k)) ∧
    pair (tableAt n d v (r+1)) (spot n (k+1)) = (a,!a) := by
  have a := (advances (protects n d v).1 r).1.readable.read
  have s := (extending n d v r r (Nat.le_refl _)).1
  have t := (extending n d v (r+1) (r+1) (Nat.le_refl _)).1
  rw [state,← s] at t
  have e : Ruler.frame (tableAt n d v r) (24-stage (route (2*n+r))) (gateSite n r) =
      law (pair (tableAt n d v r) (spot n (2*n+r))) := by
    unfold tableAt array
    rw [shift,spots,gateSite]
    unfold localRow zoom
    rw [Line.translated_right,displacement,Int.add_sub_cancel]
    unfold localRow zoom at a
    rw [Line.translated_right] at a
    exact a
  dsimp only
  rw [e]
  exact ⟨rfl,t⟩

open Append (Letter)

def encode : Option Letter → Pair
  | some .zero => (false,true)
  | some .one => (true,true)
  | some .padding => (true,false)
  | Option.none => (false,false)

def decode (p : Pair) : Option Letter :=
  if p.1 then (if p.2 then some .one else some .padding)
  else if p.2 then some .zero else Option.none

theorem decoded (u : Option Letter) : decode (encode u) = u := by
  cases u with
  | some b => cases b <;> rfl
  | none => rfl

theorem test (u : Option Letter) : law (encode u) = decide (u = some .zero) := by
  cases u with
  | some b => cases b <;> rfl
  | none => rfl

def code (ws : List Letter) (i : Nat) :=
  if i%2=0 then encode ws[i/2]? else encode (some .padding)
def reserve (i : Nat) := !(route i)
def tape (ws : List Letter) (r : Nat) := tableAt ws.length (code ws) reserve r

def symbol (ws : List Letter) (i : Nat) :=
  if i ≤ 2*ws.length then (if i%2=0 then ws[i/2]? else some .padding)
  else if i%2=1 then some .zero else some .padding

theorem marker (ws : List Letter) (i : Nat) :
    symbol ws i = Option.none ↔ i=2*ws.length := by
  unfold symbol
  split <;> split <;> simp [List.getElem?_eq_none_iff] <;> omega

theorem initial_code (ws : List Letter) : code ws (2*ws.length) = (false,false) := by
  rw [code,if_pos (by omega),show 2*ws.length/2=ws.length by omega,
    List.getElem?_eq_none (Nat.le_refl _)]
  rfl

theorem blank_code (k : Nat) :
    state (false,false) (k+1) =
       if k%2=0 then encode (some .zero) else encode (some .padding) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,ih]
    by_cases q : k%2=0
    · rw [if_pos q,if_neg (by omega)]
      rfl
    · rw [if_neg q,if_pos (by omega)]
      rfl

theorem observes (ws : List Letter) (r i : Nat) (le : i ≤ 2*ws.length+r) :
    let y := tape ws r
    pair y (spot ws.length i) = encode (symbol ws i) ∧
    Ruler.frame y 37 (receiver ws.length i) = !(decide (symbol ws i = some .zero)) := by
  rw [← test]
  rcases Nat.lt_trichotomy i (2*ws.length) with lt|eq|gt
  · have a := parallel ws.length (code ws) reserve r i lt
    have b : code ws i = encode (symbol ws i) := by
      rw [symbol,if_pos (by omega),code]
      by_cases p : i%2=0 <;> simp [p]
    rw [b] at a
    have bit (x y : Bool) : ((!y) ^^ (x ^^ y)) = !x := by decide +revert
    exact ⟨a.1,a.2.2.trans (bit _ _)⟩
  · subst i
    have a := extending ws.length (code ws) reserve r 0 (Nat.zero_le _)
    rw [Nat.add_zero,state,initial_code] at a
    rw [(marker _ _).2 rfl]
    exact a
  · obtain ⟨k,rfl⟩ : ∃ k, i = 2*ws.length+(k+1) := ⟨i-2*ws.length-1,by omega⟩
    have a := extending ws.length (code ws) reserve r (k+1) (by omega)
    have b : state (code ws (2*ws.length)) (k+1) = encode (symbol ws (2*ws.length+(k+1))) := by
      rw [symbol,if_neg (by omega),initial_code,blank_code]
      by_cases q : k%2=0
      · rw [if_pos q,if_pos (by omega)]
      · rw [if_neg q,if_neg (by omega)]
    rw [b] at a
    exact a

end Rule30.Recurrent.Couple
