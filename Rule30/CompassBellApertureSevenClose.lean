import Rule30.CompassBellApertureSevenTimes

/-!
A finite control word closes the receiver by backing site 0 with an
alternating left tail. All testing, including after closure, is by
the same two fixed sites. This version needs a scheduled cutoff.
-/
namespace Rule30.Watched.Control.Seven.Edge

def alternating : Rail := fun j => decide (j%2=0)

def schedule : Nat → Nat → Rail
  | _,0 => alternating
  | d,n+1 => shove (schedule (d+1) n) (clock d)

def window (d n : Nat) (s : Row) : Row := fun i =>
  if i≤0 then schedule d n (-i).toNat else s i

def Closed (s : Row) := ∀ i : Nat,s (-↑i)=alternating i

theorem Closed.next {s : Row} (h : Closed s) : Closed (step s) := by
  intro i
  rw [step,show -↑i-(1:Int) = -↑(i+1:Nat) by omega,h,h]
  cases i with
  | zero => simp [alternating,localRule]
  | succ j =>
    rw [show -↑(j+1:Nat)+(1:Int) = -↑j by omega,h]
    have q : (j+1+1)%2=j%2 := by omega
    by_cases a : j%2=0
    · rw [alternating,alternating,alternating,q,a,show (j+1)%2=1 by omega]
      rfl
    rw [alternating,alternating,alternating,q,show j%2=1 by omega,show (j+1)%2=0 by omega]
    rfl

theorem Closed.silent {s : Row} (h : Closed s) : ¬alarm.eventually s := by
  rintro ⟨t,b⟩
  have a : Closed (run s t) := by
    clear b
    induction t with
    | zero => exact h
    | succ t ih => exact ih.next
  rw [Watched.alarm_iff] at b
  exact Bool.noConfusion ((a 0).symm.trans b.1)

theorem already (d : Nat) (s : Row) : Closed (window d 0 s) := by
  intro i
  rw [window,if_pos (by omega),show (- -↑i:Int).toNat=i by omega,schedule]

private theorem restored (r : Rail) (c : Bool) (n : Nat) :
    localRule (shove r c (n+1)) (shove r c n) (pairs r (c,false) n).2=r n := by
  rw [shove,shove,pairs]
  change localRule (localRule (r n) _ _) _ _=r n
  cases pairs r (c,false) n with
  | mk a b => cases a <;> cases b <;> cases r n <;> rfl

theorem leftWindow (d n : Nat) (s : Row) (j : Nat) :
    window d n s (-↑j)=schedule d n j := by
  rw [window,if_pos (by omega),show (- -↑j:Int).toNat=j by omega]

theorem event {s : Row} {d : Nat} (a : s 0=clock d) (n : Nat) :
    alarm.fires (window d (n+1) s) ↔ alarm.fires s := by
  rw [Watched.alarm_iff,Watched.alarm_iff,window,window,if_pos (by decide),if_neg (by decide),
    a,schedule]
  rfl

theorem pass {s : Row} {d : Nat} (h : Live d s) (n : Nat) :
    step (window d (n+1) s)=window (d+1) n (step s) := by
  funext i
  by_cases a : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i= -↑j := ⟨(-i).toNat,by omega⟩
    rw [step,show -↑j-(1:Int) = -↑(j+1:Nat) by omega,leftWindow,leftWindow,leftWindow,schedule]
    have u := restored (schedule (d+1) n) (clock d) j
    cases j with
    | succ j =>
      rw [show -↑(j+1:Nat)+(1:Int) = -↑j by omega,leftWindow,schedule]
      exact u
    | zero =>
      rw [show -↑(0:Nat)+(1:Int)=1 by decide,window,if_neg (by decide)]
      have e : clock d=false → s 1=false := fun b => Bool.eq_false_iff.mpr
        (fun v => h.quiet ((Watched.alarm_iff _).mpr ⟨(centerBit h).trans b,v⟩))
      rw [←u,head]
      cases c : clock d with
      | false => rw [e c];rfl
      | true => simp [localRule]
  have g (k : Int) (l : 0≤k) : window d (n+1) s k=s k := by
    by_cases b : k=0
    · subst k;rw [window,if_pos (by decide),schedule,centerBit h];rfl
    rw [window,if_neg (by omega)]
  rw [step,g _ (by omega),g _ (by omega),g _ (by omega),window,if_neg a,step]

end Rule30.Watched.Control.Seven.Edge
