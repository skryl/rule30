import Rule30.QueueDialPrismRange

/-! The front oscillator is started and retuned by moving signals.
At startup its first interval is half the setup delay. A live low
uses four fifths of the pop delay. A high simply copies the delay. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 600000

def crawl (t : Nat) := (t+4)/5
def stride (t : Nat) := (2*t+6)/7

theorem pace (t : Nat) :
    crawl (t+1)=crawl t+(if t%5=0 then 1 else 0) ∧
    stride (t+1)=stride t+(if t%7=0 ∨ t%7=3 then 1 else 0) := by
  unfold crawl stride
  constructor
  · split <;> omega
  have step : (t%7=0 ∨ t%7=3) ↔ (2*t+6)%7≥5 := by
    have g : t%7=0 ∨ t%7=1 ∨ t%7=2 ∨ t%7=3 ∨ t%7=4 ∨ t%7=5 ∨ t%7=6 := by omega
    rw [Nat.add_mod,Nat.mul_mod 2 t 7]
    rcases g with a|a|a|a|a|a|a <;> rw [a] <;> decide
  simp only [step]
  split <;> omega

def reflect (motion : Nat → Nat) (e b s : Nat) :=
  e≤b ∧ ∃d,motion (tick b+d-tick e)=d ∧
    (∀k<d,k<motion (tick b+k-tick e)) ∧ tick s=tick b+d+d

theorem crawlDelay (h t : Nat) : reflect crawl 0 (2*h) t ↔ t=2*h+h := by
  unfold reflect crawl tick
  constructor
  · rintro ⟨_,d,a,f,g⟩
    by_cases k : h<d
    · have := f _ k;omega
    omega
  exact fun u => ⟨by omega,h,by omega,fun k l => by omega,by omega⟩

theorem strideDelay (e h t : Nat) :
    reflect stride e (e+10*h) t ↔ t=e+10*h+8*h := by
  unfold reflect stride tick
  constructor
  · rintro ⟨_,d,a,f,g⟩
    by_cases k : 8*h<d
    · have := f _ k;omega
    omega
  exact fun u => ⟨by omega,8*h,by omega,fun k l => by omega,by omega⟩

def tune (bit : Bool) (e b t : Nat) :=
  if bit then mirror e b t else reflect stride e b t

theorem tuned (bit : Bool) (e h b t : Nat) (g : b=e+h*(10-2*bit.toNat)) :
    tune bit e b t ↔ t=b+h*8 := by
  cases bit
  · rw [show b=e+10*h by simp at g;omega,tune,if_neg Bool.false_ne_true,strideDelay]
    omega
  have k : b=e+8*h := by simp at g;omega
  rw [tune,if_pos rfl,returned e b _ (by omega)];omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Prism
