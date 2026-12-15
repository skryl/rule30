import Rule30.DrainCompute

/-! Projection of one compute pass, including multiple occurrences of the
marked instruction and arbitrary gaps between live data letters. -/
namespace Rule30.Drain
open Plan (Target)
open CTS (next Config)
variable (p : Target) (q : p.Phase)

theorem during_cons (c : Config p.prog) (n : Nat) :
    p.during c (n+1) ↔ p.marked c ∨ p.during (next c) n := by
  constructor
  · rintro ⟨i,hi,h⟩
    cases i with
    | zero => exact .inl h
    | succ i => exact .inr ⟨i,by omega,h⟩
  · rintro (h|⟨i,hi,h⟩)
    · exact ⟨0,by omega,h⟩
    · exact ⟨i+1,by omega,h⟩

theorem pop (b : Bool) (v : Word) :
    next (p := p.prog) ⟨q,b::v⟩=⟨p.inc q,v++p.emit q b⟩ := by
  cases b <;> simp [next,Target.emit,Target.inc]

theorem pass (v : Tape) (r : Nat) (w : Word) :
    let c : Config p.prog := ⟨move p q r,bits v++w⟩
    let u := (machine p).out (.compute,q) r v
    iterateSource next c (bits v).length=⟨move p q (r+(bits v).length),w++bits u⟩ ∧
      (0<marks u ↔ p.during c (bits v).length) := by
  induction v generalizing r w with
  | nil => simp [bits,marks,sum,Machine.out,iterateSource,Target.during]
  | cons a v ih =>
    dsimp only
    rw [output]
    simp only [count,emit,bits_append,marks,sum_join]
    cases a with
    | warn =>
      simpa only [write,Token.data,Nat.add_zero,show bits (.warn::v)=bits v by rfl,
        show bits []=[] by rfl,List.nil_append,sum,Nat.zero_add] using ih r w
    | clock b =>
      obtain ⟨h,_,_,g⟩ := time_letters (capacity p.width)
      simp only [marks] at g
      simp only [write,Token.data,Nat.add_zero,show bits (.clock b::v)=bits v by rfl,
        h,List.nil_append,g,Nat.zero_add]
      exact ih r w
    | bit b =>
      obtain ⟨e,f,_,_⟩ := letter p (move p q r) b
      obtain ⟨g,h⟩ := ih (r+1) (w++p.emit (move p q r) b)
      simp only [next_bit,List.append_assoc,marks] at g h f
      have z : r+((bits v).length+1)=r+1+(bits v).length := by omega
      simp only [Token.data,show bits (.bit b::v)=b::bits v by rfl,List.cons_append,
        List.length_cons,iterateSource,during_cons,pop,z,next_bit,List.append_assoc,
        e,f]
      refine ⟨g,?_⟩
      rw [←h]
      simp only [Target.marked,List.head?_cons,Option.some.injEq]
      by_cases a : move p q r=p.mark ∧ b=true
      · rw [if_pos a,or_iff_left_of_imp (fun _ => a)]
        exact iff_of_true (by omega) a
      · rw [if_neg a,or_iff_right a,Nat.zero_add]

def source (v : Tape) : Config p.prog := ⟨q,bits v⟩

theorem project (v : Tape) :
    let u := (machine p).out (.compute,q) 0 v
    let q' := move p q (bits v).length
    iterateSource next (source p q v) (bits v).length=source p q' u ∧
      (0<marks u ↔ p.during (source p q v) (bits v).length) := by
  have e : move p q 0=q := Fin.ext (by simp [move,slot,Nat.mod_eq_of_lt q.isLt])
  simpa [source,e] using pass p q v 0 []

end Rule30.Drain
