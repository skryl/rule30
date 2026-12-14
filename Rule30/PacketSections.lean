import Rule30.PacketTraverse

/-!
Run the diagonal transducer over any finite subword while retaining
the whole earlier prefix. The entering and leaving key sequences
are linked by 'through'.
-/
namespace Rule30.Diagonal.Packets
open Sections
open GrowingWord (append write last scan length_write)

theorem through_size (p : List Digit) (ks : List Key) : (through p ks).1.length = p.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    dsimp only [through]
    rw [length_write,ih]

variable {u v : Tape} {n : Nat} {p : List Digit}

theorem past_keys (h : drop u n = append p v) (pos : 0<n) (long : 0<p.length) (k : Nat) :
    keys u (n+p.length-1) k = (through p (keys u (n-1) k)).2 := by
  have at_cut (i : Nat) :
      drop (powers u i) n =
        append (through p (keys u (n-1) i)).1 (applyKeys (through p (keys u (n-1) i)).2 v) := by
    have e := sectionAt u (n-1) i
    rw [Nat.sub_add_cancel pos,h,split] at e
    exact e
  induction k with
  | zero => rfl
  | succ k ih =>
    let ks := keys u (n-1) k
    let q := classify (powers u (k+1) (n-1))
    let x := (through p ks).1
    let t := applyKeys (through p ks).2 v
    have len : x.length = p.length := through_size _ _
    have e : drop (powers u (k+1)) n = scan (digit q) (append x t) := by
      have f := Sections.cut (powers u k) (n-1)
      rw [Nat.sub_add_cancel pos,at_cut] at f
      rw [GrowingWord.scan,classify_digit]
      exact f
    have atEnd := congrFun e (x.length-1)
    rw [drop,final_carry _ _ _ (by omega),len,show n+(p.length-1)=n+p.length-1 by omega] at atEnd
    rw [keys,keys,ih,atEnd]
    rfl

theorem past_data (u : Tape) (n k : Nat) (pos : 0<n) :
    drop (powers u k) n = applyKeys (keys u (n-1) k) (drop u n) := by
  have e := sectionAt u (n-1) k
  rwa [Nat.sub_add_cancel pos] at e

theorem active_keys (h : Active u n) :
    ∃ b : Bool, keys u (n-1) 3 =
      [if b then .add else .reflect,.complement,.reflect] := by
  have e := Sweep.cell (turn u) (n-1)
  rw [h.first] at e
  have g : turn (turn u) (n-1) = GrowingWord.three := by
    have high := h.second
    rw [e] at high ⊢
    exact (show ∀ a : Digit, (send zero a).1 = true → send zero a = GrowingWord.three by
      rintro ⟨a,b⟩;cases a <;> cases b <;> decide) _ high
  have a := Sweep.cell (turn (turn u)) (n-1)
  rw [g] at a
  let v := Sweep.carry (turn (turn (turn u))) (n-1)
  refine ⟨(send GrowingWord.three v).2,?_⟩
  have key : classify (turn (turn (turn u)) (n-1)) =
      if (send GrowingWord.three v).2 then .add else .reflect := by
    rw [a]
    exact (show ∀ q : Digit, classify (send GrowingWord.three q) =
      if (send GrowingWord.three q).2 then .add else .reflect by
        rintro ⟨a,b⟩;cases a <;> cases b <;> decide) v
  simp only [keys,powers,key,g,h.first]
  rfl

end Rule30.Diagonal.Packets
