import Rule30.DoubleRelayBobbinTrackSymbols

/-! The lane selector keeps its stride on every legal transition. Subtracting a frame length gives exactly the following offset, including a quarter-stride residue at the last frame. -/
namespace Rule30.DoubleRelay.Bobbin.Track

set_option Elab.async false

theorem Lane.divides (l : Lane) {B : Nat} : l.stride B ∣ 16*B := by
  cases l with
  | even | odd => exact ⟨2,by simp only [stride];omega⟩
  | before | after => exact ⟨1,by simp [stride]⟩
  | stop | rest => exact ⟨8,by simp only [stride];omega⟩

variable {α : Type} {c : Controller α} {l : Lane} {s : Sym α} {B N : Nat}

private theorem cellFacts {lead : Bool} {x : α} (h : legal c l (.cell lead x)) (B : Nat) :
    ok c l (.cell lead x)=true ∧ (next c l (.cell lead x)).stride B=l.stride B ∧
    live (next c l (.cell lead x))=live l := by
  rw [legal] at h
  rw [ok,next]
  cases hk : c.kind x <;> rw [hk] at h
  · subst l
    cases lead <;> exact ⟨rfl,rfl,rfl⟩
  · subst l
    exact ⟨rfl,rfl,rfl⟩
  · rcases h with rfl|rfl <;> cases c.flag x <;> exact ⟨rfl,rfl,rfl⟩
  rcases h with rfl|⟨f,rfl|rfl⟩
  · cases c.flag x <;> exact ⟨rfl,rfl,rfl⟩
  all_goals rw [f]; exact ⟨rfl,rfl,rfl⟩

theorem legal_ok (h : legal c l s) : ok c l s=true := by
  cases s with
  | last => contradiction
  | cell lead x => exact (cellFacts h 0).1
  | _ => exact h

theorem legal_stride (h : legal c l s) (B : Nat) :
    (next c l s).stride B=l.stride B := by
  cases s with
  | cell lead x => exact (cellFacts h B).2.1
  | _ => rfl

theorem legal_live (h : legal c l s) : live (next c l s)=live l := by
  cases s with
  | cell lead x => exact (cellFacts h 0).2.2
  | _ => rfl

private theorem stable (l : Lane) (hB : 2≤B) {m : Nat} (h : l.stride B ∣ m) :
    (l.offset B+l.stride B-m%l.stride B)%l.stride B=l.offset B := by
  rw [Nat.mod_eq_zero_of_dvd h,Nat.sub_zero,Nat.add_mod_right,
    Nat.mod_eq_of_lt (l.bound hB)]

private theorem remove (l : Lane) (hn : 16*B ∣ N) (m : Nat) :
    (N+(16*B+m))%l.stride B=m%l.stride B := by
  have h : l.stride B ∣ N+16*B := Nat.dvd_add (Nat.dvd_trans l.divides hn) l.divides
  rw [←Nat.add_assoc,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_mod]

private theorem phase (l : Lane) (_hB : 2≤B) {d e : Nat}
    (hd : d<l.stride B) (he : e<l.stride B)
    (h : l.offset B+l.stride B=d+e ∨ l.offset B=d+e) :
    (l.offset B+l.stride B-d%l.stride B)%l.stride B=e := by
  rw [Nat.mod_eq_of_lt hd]
  rcases h with h|h
  · rw [h,Nat.add_sub_cancel_left,Nat.mod_eq_of_lt he]
  rw [show l.offset B+l.stride B-d=e+l.stride B by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt he]

theorem legal_next (h : legal c l s) (hB : 2≤B) (hn : 16*B ∣ N) (he : 2∣B) :
    (l.offset B+l.stride B-(N+width c B s)%l.stride B)%l.stride B=
      (next c l s).offset B := by
  have r : l.stride B ∣ N := Nat.dvd_trans l.divides hn
  have t : l.stride B ∣ N+16*B := Nat.dvd_add r l.divides
  cases s with
  | junk => exact stable l hB r
  | guard | shadow => exact stable l hB t
  | last => contradiction
  | cell lead x =>
    rw [width,remove l hn,next]
    rw [legal] at h
    cases hk : c.kind x with
    | halt =>
      rw [hk] at h
      subst l
      cases lead with
      | false =>
        exact phase .rest hB (d:=0) (e:=B/2)
          (by change 0<2*B;omega) (by change B/2<2*B;omega) (Or.inr (by change B/2=0+B/2;omega))
      | true =>
        exact phase .stop hB (d:=B/2) (e:=B/2)
          (by change B/2<2*B;omega) (by change B/2<2*B;omega) (Or.inr (by change B=B/2+B/2;omega))
    | localStep =>
      rw [Nat.zero_mod,Nat.sub_zero,Nat.add_mod_right,Nat.mod_eq_of_lt (l.bound hB)]
    | «prefix» =>
      rw [hk] at h
      rcases h with rfl|rfl <;> cases hf : c.flag x
      · exact phase .even hB (d:=0) (e:=4*B)
          (by change 0<8*B;omega) (by change 4*B<8*B;omega) (Or.inr (by simp [Lane.offset]))
      · exact phase .even hB (d:=4*B) (e:=0)
          (by change 4*B<8*B;omega) (by change 0<8*B;omega) (Or.inr rfl)
      · exact phase .odd hB (d:=0) (e:=0)
          (by change 0<8*B;omega) (by change 0<8*B;omega) (Or.inr rfl)
      · exact phase .odd hB (d:=4*B) (e:=4*B)
          (by change 4*B<8*B;omega) (by change 4*B<8*B;omega)
          (Or.inl (by change 0+8*B=4*B+4*B;omega))
    | broadcast =>
      rw [hk] at h
      rcases h with rfl|⟨f,rfl|rfl⟩
      · cases hf : c.flag x
        · exact phase .before hB (d:=0) (e:=8*B)
            (by change 0<16*B;omega) (by change 8*B<16*B;omega) (Or.inr (by simp [Lane.offset]))
        · exact phase .before hB (d:=2*B) (e:=6*B)
            (by change 2*B<16*B;omega) (by change 6*B<16*B;omega)
            (Or.inr (by change 8*B=2*B+6*B;omega))
      all_goals rw [f];apply phase _ hB <;> simp [Lane.stride,Lane.offset] <;> omega

theorem final_next (c : Controller α) (h : l=.even ∨ l=.after ∨ l=.rest)
    (hB : 2≤B) (hn : 16*B ∣ N) :
    (l.offset B+l.stride B-(N+width c B .last)%l.stride B)%l.stride B=l.stride B/4 := by
  rw [width,show 18*B=16*B+2*B by omega,remove l hn]
  rcases h with rfl|rfl|rfl
  · apply phase _ hB <;> simp [Lane.stride,Lane.offset] <;> omega
  · apply phase _ hB <;> simp [Lane.stride,Lane.offset] <;> omega
  simp only [Lane.stride,Lane.offset,Nat.mod_self,Nat.sub_zero,Nat.add_mod_right]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

end Rule30.DoubleRelay.Bobbin.Track
