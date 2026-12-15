import Rule30.QuickStopTandemControl

/-! The site-3 alarm is the sole occurrence of 11101, exactly 32 ticks
after the first empty view. This includes the independent veto traces. -/
namespace Rule30.Quick.Stop.Free.Port.Tandem

def alarm (f : Nat → Row) (t : Nat) :=
  4≤t ∧ f (t-4) 3=true ∧ f (t-3) 3=true ∧ f (t-2) 3=true ∧
    f (t-1) 3=false ∧ f t 3=true

theorem quiet {f : Nat → Row} {t : Nat} (q : ∀ j≤t,f j 3=idle j) : ¬alarm f t := by
  have v : ∀ i : Fin 11,
      ¬(idle i.val=true ∧ idle (i.val+1)=true ∧ idle (i.val+2)=true ∧
        idle (i.val+3)=false ∧ idle (i.val+4)=true) := by decide +kernel
  have m (n : Nat) (e : n≤4) (l : 4≤t) :
      idle ((t-4)%11+n)=f (t-(4-n)) 3 := by
    rw [q _ (by omega),idle,idle,show ((t-4)%11+n)%11=(t-(4-n))%11 by omega]
  rintro ⟨l,a,b,c,d,h⟩
  apply v ⟨(t-4)%11,by omega⟩
  exact ⟨(m 0 (by decide) l).trans a,(m 1 (by decide) l).trans b,
    (m 2 (by decide) l).trans c,(m 3 (by decide) l).trans d,
    (m 4 (by decide) l).trans (by simpa using h)⟩

private theorem waitingPrefix {z k t : Nat} (v : z%2^20=0xa5a8e)
    (g : clear z k=true) (l : t<11*k) : run (seedRow z) t 3=idle t := by
  have a := Port.init v
  have p := (a.path (east z (27+11*k)) (by decide) g).2.2
  have h (j : Nat) (b : j<k) : trial (seedRow z) j=false :=
    (a.visit (k:=j) (fun i e => p i (by omega))).wait
  exact a.armed.through h (by omega)

theorem early (a b : Bool) {t : Nat} (l : t<66) : path a b t 3=idle t := by
  rw [path,if_pos l]
  split
  · exact waitingPrefix (k:=2) (by decide) (by decide +kernel) (by omega)
  rw [first_row,waitingPrefix (k:=4) (by cases a <;> decide +kernel)
    (by cases a <;> decide +kernel) (by omega)]
  rw [idle,idle,show (t-22)%11=t%11 by omega]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 30000000 in
private theorem check : ∀ a b : Bool,
    startB a b%2^20=0xa5a8e ∧ clear (startB a b) (rounds a b)=true ∧
    choose (sample (raw (startB a b) (rounds a b)))=2 := by
  intro a b
  cases a <;> cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem finish (a b : Bool) :
    First (issued (second a b)) (rounds a b) ∧
    (∀ t<11*rounds a b+32,run (second a b) t 3=idle t) ∧
    (∀ t,reports (second a b) t ↔ t=11*rounds a b+32) ∧
    ∀ t,11*rounds a b+32≤t →
      ∃ j,j<34 ∧ run (second a b) (t+j) 3≠run (second a b) (t+j+11) 3 := by
  rw [second_row]
  obtain ⟨v,e,y⟩ := check a b
  have p := Port.init v
  have h := east (startB a b) (27+11*rounds a b)
  have f := p.positive h (by decide) e (by omega)
  have m := p.break_at f
  rw [arrival,choice,delay,p.prefix h (by decide) e (Nat.le_refl _),y,
    show 11*(rounds a b+2)+10=11*rounds a b+32 by omega] at m
  exact ⟨f,m⟩

theorem date (a b : Bool) : due a b=66+(11*rounds a b+32) := by
  cases a <;> cases b <;> decide

theorem clock (a b : Bool) {t : Nat} (l : t<due a b) : path a b t 3=idle t := by
  by_cases h : t<66
  · exact early a b h
  rw [date] at l
  rw [path,if_neg (by omega : ¬t<22),if_neg h,(finish a b).2.1 _ (by omega)]
  rw [idle,idle,show (t-66)%11=t%11 by omega]

theorem report (a b : Bool) (t : Nat) : alarm (path a b) t ↔ t=due a b := by
  by_cases h : t<due a b
  · exact iff_of_false (quiet (fun j m => clock a b (by omega))) (by omega)
  rw [date] at h ⊢
  have tail (j : Nat) (u : 66≤j) : path a b j=run (second a b) (j-66) := by
    rw [path,if_neg (by omega : ¬j<22),if_neg (by omega)]
  have q : alarm (path a b) t ↔ reports (second a b) (t-66) := by
    rw [alarm,reports,tail _ (by omega),tail _ (by omega),tail _ (by omega),
      tail _ (by omega),tail _ (by omega)]
    simp only [show 4≤t by omega,show 4≤t-66 by omega,
      show t-4-66=t-66-4 by omega,show t-3-66=t-66-3 by omega,
      show t-2-66=t-66-2 by omega,show t-1-66=t-66-1 by omega]
  rw [q,(finish a b).2.2.1]
  omega

theorem normal : (∀ t<230,run initial t 3=idle t) ∧
    ∀ t,reports initial t ↔ t=230 := by
  have e : path true true=run initial := funext ordinary
  constructor
  · intro t l
    rw [←ordinary]
    exact clock true true l
  intro t
  have s := report true true t
  rw [e] at s
  exact s

end Rule30.Quick.Stop.Free.Port.Tandem
