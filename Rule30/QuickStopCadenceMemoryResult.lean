import Rule30.QuickStopCadenceMemoryClock
import Rule30.QuickStopTandemAlarm

/-! A single physical 11101 exactly at the first alarm, even while the external command stream continues forever. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Memory

open Tandem (quiet)

variable {p : Program} {x : Row} {b : Bool} {n j t : Nat}

theorem prior (u : value p b n≠none) (l : j≤n) : value p b j≠none := by
  induction n with
  | zero => exact (show j=0 by omega) ▸ u
  | succ n ih =>
    by_cases e : j=n+1
    · rwa [e]
    apply ih _ (by omega)
    intro h
    apply u
    rw [value,h]
    rfl

theorem forever (a : Loop x b) (u : ∀ i,¬trips p b i) (t : Nat) :
    history p x t 3=idle t ∧ ¬Tandem.alarm (history p x) t := by
  have g (n : Nat) : value p b n≠none := by
    induction n with
    | zero => simp [value]
    | succ n ih => exact fun e => u n ⟨ih,e⟩
  exact ⟨clock a (g _),quiet (fun i _ => clock a (g _))⟩

theorem intact (a : Loop x b) (u : trips p b n) (l : t<11*n+43) :
    history p x t 3=idle t := by
  by_cases e : t<11*(n+1)
  · exact clock a (prior u.1 (by omega))
  obtain ⟨v,d⟩ := launch a u
  by_cases q : t<11*(n+1+2)
  · have m := transit v d (t:=t-11*(n+1)) (by omega)
    rw [Nat.add_sub_of_le (by omega),idle,show (t-11*(n+1))%11=t%11 by omega] at m
    exact m
  obtain ⟨y,z⟩ := fire v d
  have m := signal y z (t:=t-11*(n+1+2)) (by omega)
  rw [Nat.add_sub_of_le (by omega)] at m
  rw [m,idle,show t%11=t-11*(n+1+2) by omega]
  exact (show ∀ i : Fin 10,(0x19df5:Nat).testBit i.val=(0x1f5:Nat).testBit i.val
    by decide +kernel) ⟨_,by omega⟩

theorem report (a : Loop x b) (u : trips p b n) (t : Nat) :
    Tandem.alarm (history p x) t ↔ t=11*n+43 := by
  obtain ⟨v,d⟩ := launch a u
  obtain ⟨y,z⟩ := fire v d
  let k := n+1+2
  have g (j : Nat) (l : 11*k≤j) (r : j<11*k+18) :
      history p x j 3=(0x19df5:Nat).testBit (j-11*k) := by
    have h := signal y z (t:=j-11*k) (by omega)
    rwa [Nat.add_sub_of_le l] at h
  constructor
  · intro h
    by_cases l : t<11*n+43
    · exact False.elim (quiet (t:=t) (fun i e => intact a u (by omega)) h)
    obtain ⟨_,r,s,w,_,m⟩ := h
    by_cases f : 11*k+19≤t
    · have c := isolated y z (by unfold k at f;omega) s
      rw [show t-3+1=t-2 by omega,w] at c
      contradiction
    have bounds : 10≤t-11*k ∧ t-11*k<19 := by unfold k at *;omega
    rw [g _ (by omega) (by omega),show t-4-11*k=t-11*k-4 by omega] at r
    rw [g _ (by omega) (by omega),show t-3-11*k=t-11*k-3 by omega] at s
    rw [g _ (by omega) (by omega),show t-2-11*k=t-11*k-2 by omega] at w
    have q : ∀ i : Fin 19,10≤i.val →
        (0x19df5:Nat).testBit (i.val-4)=true →
        (0x19df5:Nat).testBit (i.val-3)=true →
        (0x19df5:Nat).testBit (i.val-2)=true → i.val=10 ∨ i.val=14 := by decide +kernel
    rcases q ⟨_,bounds.2⟩ bounds.1 r s w with f|f
    · change t-11*k=10 at f
      unfold k at f;omega
    change t-11*k=14 at f
    rw [g _ (by omega) (by omega),f] at m
    contradiction
  rintro rfl
  have q := signal y z (t:=10) (by decide)
  rw [show 11*(n+1+2)+10=11*n+43 by omega] at q
  refine ⟨by omega,?_,?_,?_,?_,q⟩
  all_goals rw [intact a u (by omega),idle]
  all_goals first
    | rw [show (11*n+43-4)%11=6 by omega];decide
    | rw [show (11*n+43-3)%11=7 by omega];decide
    | rw [show (11*n+43-2)%11=8 by omega];decide
    | rw [show (11*n+43-1)%11=9 by omega];decide

theorem firstBreak (a : Loop x b) (u : trips p b n) :
    history p x (11*n+43) 3=true ∧ idle (11*n+43)=false ∧
    ∀ t<11*n+43,history p x t 3=idle t := by
  refine ⟨((report a u _).mpr rfl).2.2.2.2.2,?_,fun _ => intact a u⟩
  rw [idle,show (11*n+43)%11=10 by omega]
  decide

end Rule30.Quick.Stop.Free.Port.Cadence.Memory
