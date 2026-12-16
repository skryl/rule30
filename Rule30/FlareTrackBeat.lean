import Rule30.DoubleRelayBobbinTrackTwo

/-! The first global high in a packed controller pass occurs two or three sweeps earlier on halt than on any live command. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Beat
open HiddenTile.Ivy.Fifo (Word)
open Weave (Machine)
set_option Elab.async false
variable {α : Type} {P u v : Word} {k h j t i : Nat} {a : Alphabet α}
  {c : Controller α} {w : List α}

theorem shape (l : u.length%2^(k+2)=2^k) :
    ∃ n,u.length=2^k*(4*n+1) := by
  refine ⟨u.length / 2^(k+2),?_⟩
  rw [Nat.mul_succ,←Nat.mul_assoc,←(quarters k).1]
  exact (Nat.div_add_mod _ _).symm.trans (by rw [l])

theorem zeroPhase (P : Word) (l : u.length%2^(k+2)=2^k) (b : t≤k) :
    ((machine P).state (false,u) t).1=false := by
  obtain ⟨n,q⟩ := shape l
  obtain ⟨v,g,_⟩ := down P u t (2^(k-t)*(4*n+1)) (by
    rw [q,←Nat.mul_assoc,←Nat.pow_add,Nat.add_sub_of_le (by omega)])
  rw [g]

theorem onePhase (P : Word) (l : u.length%2^(k+2)=2^k) :
    ((machine P).state (false,u) (k+1)).1=true := by
  obtain ⟨n,q⟩ := shape l
  obtain ⟨v,g,_⟩ := half_selection P u k n q
  rw [g]

theorem oneNonempty (P : Word) (l : u.length%2^(k+2)=2^k) :
    ((machine P).state (false,u) (k+1)).2≠[] := by
  obtain ⟨n,q⟩ := shape l
  obtain ⟨v,g,b,_⟩ := half_selection P u k n q
  rw [g]
  change v≠[]
  rw [←List.length_pos_iff,b]
  omega

private theorem stop_case (a : Alphabet α) :
    Lane.stop.stride a.B=2^(a.h+2) ∧ Lane.stop.offset a.B=2^(a.h+1) := by
  rw [Lane.stride,Lane.offset,Alphabet.B,Nat.pow_succ 2 (a.h+1),Nat.mul_comm 2]
  exact ⟨rfl,rfl⟩

private theorem even_case (a : Alphabet α) :
    Lane.even.stride a.B=2^(a.h+2+2) ∧ Lane.even.offset a.B=2^(a.h+2+1) := by
  rw [Lane.stride,Lane.offset,Alphabet.B,show a.h+2+2=a.h+1+3 by omega,
    show a.h+2+1=a.h+1+2 by omega,Nat.pow_add 2 (a.h+1) 3,Nat.pow_add 2 (a.h+1) 2]
  exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩

private theorem before_case (a : Alphabet α) :
    Lane.before.stride a.B=2^(a.h+3+2) ∧ Lane.before.offset a.B=2^(a.h+3+1) := by
  rw [Lane.stride,Lane.offset,Alphabet.B,show a.h+3+2=a.h+1+4 by omega,
    show a.h+3+1=a.h+1+3 by omega,Nat.pow_add 2 (a.h+1) 4,Nat.pow_add 2 (a.h+1) 3]
  exact ⟨Nat.mul_comm _ _,Nat.mul_comm _ _⟩

private theorem span (a : Alphabet α) (c : Controller α) (w : List α) :
    ∃k : Nat,(entry c w).stride a.B=2^(k+2) ∧ (entry c w).offset a.B=2^(k+1) ∧
      (kind c w=.halt → k=a.h) ∧ (kind c w≠.halt → k=a.h+2 ∨ k=a.h+3) := by
  have even := even_case a
  have broad := before_case a
  have stop := stop_case a
  unfold entry
  cases kind c w with
  | halt => exact ⟨a.h,stop.1,stop.2,fun _ => rfl,fun f => False.elim (f rfl)⟩
  | broadcast =>
    cases w.any c.flag
    · exact ⟨a.h+2,even.1,even.2,by simp,fun _ => .inl rfl⟩
    exact ⟨a.h+3,broad.1,broad.2,by simp,fun _ => .inr rfl⟩
  | _ => exact ⟨a.h+2,even.1,even.2,by simp,fun _ => .inl rfl⟩

theorem simulate (a : Alphabet α) (c : Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[])
    {w : List α} {u : Word} (hw : Ready c w) (r : a.Represents c w u) :
    ∃k,u.length%2^(k+2)=2^k ∧
      ((kind c w=.halt ∧ k=a.h ∧ ∃n,Select (a.program c) u k=List.replicate n false) ∨
       (kind c w≠.halt ∧ (k=a.h+2 ∨ k=a.h+3) ∧ a.Represents c (step c w) (Select (a.program c) u k))) := by
  obtain ⟨v,p,rfl⟩ := r
  obtain ⟨t,f,g⟩ := trace c (a.extra c) ne hw p
  obtain ⟨k,m,z,s,b⟩ := span a c w
  have d := a.end_offset c f
  rw [m,z] at d
  refine ⟨k,finish_mod d,?_⟩
  have y : Select (a.program c) (a.raw c v) k =
      (a.scan c (entry c w) v).flatMap (emit (a.program c)) := by
    rw [Select,Alphabet.scan,m,z]
  rw [y]
  by_cases h : kind c w=.halt
  · have j : live (entry c w)=false := by rw [entry,h];rfl
    obtain ⟨n,q⟩ := a.scan_stop c f j
    exact .inl ⟨h,s h,n,by rw [q,Alphabet.zero_emit];rfl⟩
  rw [a.scan_live c f ((entry_live c w).mpr h),Alphabet.restore]
  exact .inr ⟨h,b h,_,g h,rfl⟩

end Rule30.DoubleRelay.Bobbin.Track.Beat
