import Rule30.DoubleRelayBobbinTrackSymbols
import Rule30.DoubleRelayBobbinTrackTrim

/-! The two outer symbols of every nonpadding expansion have room for
the alignment slots. The one potential lane overlap can only affect junk. -/
namespace Rule30.DoubleRelay.Bobbin.Track
set_option Elab.async false
variable {α : Type}

theorem width_lo (c : Controller α) (B : Nat) {s : Sym α} (h : s≠.junk) :
    16*B≤width c B s := by
  cases s <;> simp only [width] <;> first | contradiction | omega

theorem width_hi (c : Controller α) (B : Nat) (s : Sym α) :
    width c B s≤20*B := by
  cases s with
  | cell b x =>
    have a : 16*B+B/2 ≤ 20*B := by omega
    have p : 16*B+4*B ≤ 20*B := by omega
    have d : 16*B+2*B ≤ 20*B := by omega
    cases h : c.kind x <;> simp only [width,h] <;> (try split) <;> first | exact a | exact p | exact d | omega
  | _ => simp only [width];omega

theorem parts_left (c : Controller α) (l : Lane) (s : Sym α) :
    (parts c l s).1 ≠ .junk := by
  cases s <;> simp [parts]
  split <;> simp

theorem parts_right (c : Controller α) (l : Lane) (s : Sym α) :
    ∃p y, (parts c l s).2=p++[y] ∧ y ≠ .junk := by
  cases s with
  | junk | guard | last | shadow _ => exact ⟨[],_,rfl,by simp⟩
  | cell b x =>
    simp only [parts]
    split
    · exact ⟨[],_,rfl,by simp⟩
    rename_i y ys _
    rcases List.eq_nil_or_concat ys with rfl|⟨t,z,rfl⟩
    · exact ⟨[],_,rfl,by simp⟩
    exact ⟨.cell b y :: t.map (.cell false),.cell false z,
      by simp [mark,List.concat_eq_append],by simp⟩

theorem ok_overlap {c : Controller α} {s : Sym α}
    (a : ok c .odd s=true) (b : ok c .before s=true) : s=.junk := by
  cases s <;> simp [ok] at a b ⊢ <;> contradiction

end Rule30.DoubleRelay.Bobbin.Track
