import Rule30.HiddenTileIvyLanding
import Rule30.HiddenTileIvyFalling

/-! Fixed time offsets at site zero for every finite instruction
table that stays in the representable tape alphabet. The four
samples include the case of an initially empty tape. -/
namespace Rule30.HiddenTile.Ivy.Fifo
open CTS (Program)
variable {x : Row} {p : Program} {w : Word} {n : Nat}

theorem Loaded.four (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    beats (run x) 164 t ↔ ∃k,t=period*k+24616 ∧ line p w k=[] := by
  rw [Ready.beats g]
  apply exists_congr
  intro k
  rw [stateAt a,(a _).empty,anchor,gate,Nat.add_assoc]

theorem Loaded.five (g : Loaded x p w) (a : Fits p w) (t : Nat) :
    landing (run x) t ↔ ∃k,t=period*k+24616 ∧ line p w k≠[] ∧ line p w (k+1)=[] := by
  rw [Ready.landing g]
  apply exists_congr
  intro k
  rw [stateAt a,stateAt a,(a _).empty,ne_eq,(a _).empty,anchor,gate,Nat.add_assoc]

theorem Loaded.fresh (g : Loaded x p w) (a : Fits p w) (e : Ended p w n) (t : Nat) :
    landing (run x) t ↔ 0<n ∧ t=period*(n-1)+24616 := by
  rw [g.five a]
  unfold Ended at e
  simp only [ne_eq,e]
  unfold period
  constructor
  · rintro ⟨k,rfl,l,u⟩
    omega
  rintro ⟨z,rfl⟩
  exact ⟨_,rfl,by omega,by omega⟩

theorem fixedProgram (p : Program) :
    ∃e : Encoding,(∀w,Loaded (e.row w) p w) ∧ ∀w,Fits p w →
      ((∃t,beats (run (e.row w)) 164 t) ↔ Halts CTS.next CTS.halted (CTS.initial p w)) ∧
      ∀t,landing (run (e.row w)) t ↔
        ∃k,t=period*k+24616 ∧ line p w k≠[] ∧ line p w (k+1)=[] := by
  obtain ⟨e,g,_⟩ := installation p
  refine ⟨e,g,fun w h => ⟨?_,(g w).five h⟩⟩
  constructor
  · rintro ⟨t,q⟩
    obtain ⟨k,_,v⟩ := ((g w).four h t).mp q
    exact ⟨k,v⟩
  rintro ⟨k,v⟩
  exact ⟨_,((g w).four h _).mpr ⟨k,rfl,v⟩⟩

end Rule30.HiddenTile.Ivy.Fifo
