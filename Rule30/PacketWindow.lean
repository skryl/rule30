import Rule30.PacketFields

/-!
A finite-window rule with completely arbitrary suffix. A stored low
bit of the next digit is updated by the selected command. A NAND
choice therefore toggles this bit exactly when both controls are true.
-/
namespace Rule30.Diagonal.Packets
open Sections (Same)
open Forward (Op act options)

structure Window (u : Tape) (n : Nat) (x : Bool) (c : Op) : Prop where
  active : Active u n
  block : ∀ i < 228, u (n+i) = if i=0 then (true,x) else letter c i

variable {u v : Tape} {n : Nat} {x : Bool} {c : Op}

theorem Frame.window {w : Stream} (h : Frame u n x w) : Window u n x (w 0) := by
  refine ⟨h.active,?_⟩
  intro i hi
  have a := congrFun h.data i
  rw [Sections.drop,marked,stream,Nat.div_eq_of_lt hi,Nat.mod_eq_of_lt hi] at a
  exact a

theorem Window.complete (h : Window u n x c) :
    ∃ v, Frame v n x (fun _ => c) ∧ Same (n+228) u v := by
  have a := h.active.splice x (fun _ => c)
  refine ⟨_,a,?_⟩
  intro i hi
  by_cases lt : i<n
  · exact (if_pos lt).symm
  have e := (h.block (i-n) (by omega)).trans (a.window.block _ (by omega)).symm
  rwa [show n+(i-n)=i by omega] at e

theorem xor_invariant (h : Same n u v) (t : Nat) :
    ((powers u t n).2 ^^ (powers v t n).2) = ((u n).2 ^^ (v n).2) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e : Sweep.carry (turn (powers u t)) n = Sweep.carry (turn (powers v t)) n := by
      cases n with
      | zero => rfl
      | succ n => exact (h.many t).step n (by omega)
    rw [powers,powers,Sweep.cell,Sweep.cell,e,← ih]
    simp only [send,localRule]
    exact (show ∀ a b d : Bool, ((a ^^ d) ^^ (b ^^ d)) = (a ^^ b) by decide) _ _ _

/-- The alternate initial target bit is free. Prefix growth and the
new two-carry test persist for every continuation after this command. -/
theorem Window.advance (h : Window u n x c) :
    Active (powers u 84) (n+228) ∧ Shape (powers u 84) (n+228) (act c x) ∧
    (powers u 84 (n+228)).2 = (!(u (n+228)).2 ^^ act c x) := by
  obtain ⟨v,a,e⟩ := h.complete
  have same : Same (n+228) (powers v 84) (powers u 84) :=
    fun i hi => (e.many 84 i hi).symm
  refine ⟨a.next.active.prefix same,⟨a.shape.long,?_⟩,?_⟩
  · intro i hi
    exact (same _ (by omega)).symm.trans (a.shape.tail i hi)
  have f := xor_invariant e 84
  have g := congrFun a.data 228
  rw [Sections.drop,marked,if_neg (by decide),stream,show 228%228=0 by decide,
      (commands _).1] at g
  rw [a.next.here,g] at f
  dsimp only at f
  exact (show ∀ a b d : Bool, (a ^^ b) = (d ^^ true) → a = (!d ^^ b) by decide) _ _ _ f

theorem Window.toffoli {b : Bool} (h : Window u n x (options true (!b))) :
    (powers u 84 (n+228)).2 = ((u (n+228)).2 ^^ (x && b)) := by
  rw [h.advance.2.2]
  exact (show ∀ a b d : Bool, (!d ^^ act (options true (!b)) a) = (d ^^ (a && b)) by
    decide +kernel) _ _ _

/-- Put only a finite word before the arbitrary target and exterior. -/
theorem install {p : List Digit} (h : Guarded p) (x : Bool) (c : Op) (t : Tape) :
    Window (GrowingWord.append (p++block x c) t) p.length x c := by
  rw [GrowingWord.append_join]
  refine ⟨(guarded p _).mp h,?_⟩
  intro i hi
  rw [GrowingWord.beyond,GrowingWord.inside _ _ _ (by rw [block_size];exact hi)]
  have e := pick_block x c hi
  rw [pick,List.getElem?_eq_getElem (by rw [block_size];exact hi),Option.getD_some] at e
  exact e

theorem independent {p : List Digit} (h : Guarded p) (x b d a : Bool) (t : Tape) :
    let q := p++block x (options true (!b))
    let u := GrowingWord.append q (GrowingWord.put (a,d) t)
    u q.length = (a,d) ∧ (powers u 84 q.length).2 = (d ^^ (x && b)) := by
  dsimp only
  have f := (install h x (options true (!b)) (GrowingWord.put (a,d) t)).toffoli
  have e := GrowingWord.beyond (p++block x (options true (!b))) (GrowingWord.put (a,d) t) 0
  rw [Nat.add_zero] at e
  rw [← block_size x (options true (!b)),← List.length_append,e] at f
  exact ⟨e,f⟩

end Rule30.Diagonal.Packets
