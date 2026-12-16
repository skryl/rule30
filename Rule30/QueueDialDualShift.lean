import Rule30.QueueDialDualFlight

/-! The two guard events survive a single cell change. The
intermediate ticks stay silent. The pulses exchange places. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
open Vote (Bits)
open Ruler (frame)

private theorem off {y : Row} (h : ∀b c,seen (Solo.view y) (Common.template b c)=false) :
    Solo.strobe y=false := by
  rw [←Bool.not_eq_true,Solo.strobe,List.any_eq_true]
  rintro ⟨w,_,q⟩
  rw [Bool.and_eq_true,Solo.guard,Bool.and_eq_true] at q
  exact Bool.false_ne_true ((h w.b w.c).symm.trans q.1.1)

variable (v : Bits)

theorem between (t : Nat) (l : 0<t) (h : t<delay) :
    Solo.strobe (frame (fork v) t)=false ∧ late (frame (fork v) t)=false := by
  have q := quiet v t l h
  constructor
  · apply off
    intro b c
    apply q
    cases b <;> cases c <;> decide
  rw [←Bool.not_eq_true,late,Bool.or_eq_true]
  rintro (g|g)
  · rw [steady,List.any_eq_true] at g
    obtain ⟨w,_,a⟩ := g
    rw [Bool.and_eq_true,guard,Bool.and_eq_true] at a
    have k (b c : Bool) : template b c∈patterns := by cases b <;> cases c <;> decide
    exact Bool.false_ne_true ((q _ (k _ _)).symm.trans a.1.1)
  rw [correction,List.any_eq_true] at g
  obtain ⟨u,e,a⟩ := g
  exact Bool.false_ne_true ((q u (List.mem_append.mpr (.inr e))).symm.trans a)

def matchesWord (w u : Nat) := cells.all fun i => w.testBit i==u.testBit i

private theorem seenAt (w : Nat) :
    seen (Solo.view (frame (fork v) delay)) w=matchesWord (arrival v) w := by
  have z (i : Nat) :
      Solo.view (frame (fork v) delay) (Common.pin+↑i)=(arrival v).testBit i := by
    rw [Solo.view,show Common.pin+↑i-Tall.base+5=18+↑i by unfold Tall.base;omega,reached]
  simp only [seen,matchesWord,z]

theorem secondPair : Solo.strobe (frame (fork v) delay)=false ∧
    late (frame (fork v) delay)=true := by
  constructor
  · apply off
    intro b c
    rw [seenAt]
    rcases v with ⟨a,u,w⟩
    cases a <;> cases u <;> cases w <;> cases b <;> cases c <;> decide +kernel
  rw [late,Bool.or_eq_true]
  right
  rw [correction,List.any_eq_true]
  refine ⟨other v.b v.c,?_,?_⟩
  · cases v.b <;> cases v.c <;> decide
  rw [seenAt]
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem secondRoute :
    let x := frame (fork v) delay
    x 35=(!v.c) ∧ x 34=true ∧ x 24=v.b ∧
    x 18=(if v.c then v.a ^^ v.b else v.a) := by
  dsimp only
  have a := reached v 0
  have b := reached v 6
  have p := reached v 16
  have c := reached v 17
  change frame (fork v) delay 18=_ at a
  change frame (fork v) delay 24=_ at b
  change frame (fork v) delay 34=_ at p
  change frame (fork v) delay 35=_ at c
  rw [a,b,p,c]
  rcases v with ⟨e,f,g⟩
  cases e <;> cases f <;> cases g <;> decide

theorem firstRoute :
    fork v 35=(!v.c) ∧ fork v 24=(!v.b) ∧ fork v 18=(!v.a) := by
  have g : Solo.read (earlyRow v)=v := Solo.selected v _ (Solo.first v).1
  have p := congrArg Bits.a g
  have q := congrArg Bits.b g
  have r := congrArg Bits.c g
  simp only [Solo.read] at p q r
  simp [fork,flip,r,←p,←q]

theorem switches :
    strobe (fork v)=(!v.c) ∧
    (∀t,0<t → t<delay → strobe (frame (fork v) t)=false) ∧
    strobe (frame (fork v) delay)=v.c := by
  refine ⟨?_,?_,?_⟩
  · rw [strobe,(firstRoute v).1,(firstPair v).2.2.1,(firstPair v).2.2.2]
    simp
  · intro t l h
    rw [strobe,(between v t l h).1,(between v t l h).2]
    simp
  rw [strobe,(secondRoute v).1,(secondPair v).1,(secondPair v).2]
  cases v.c <;> decide

theorem alternate :
    alarm (fork v)=(!v.c && (v.a || v.b)) ∧
    alarm (frame (fork v) delay)=(v.c && (v.a && v.b)) ∧
    ((∃ t≤delay, alarm (frame (fork v) t)=true) ↔
      Halts CTS.next CTS.halted (Tri.start (Tri.flipC v))) := by
  have a : alarm (fork v)=(!v.c && (v.a || v.b)) := by
    rw [alarm,(switches v).1,result,(firstRoute v).1,(firstRoute v).2.1,(firstRoute v).2.2]
    cases v.c <;> simp
  have b : alarm (frame (fork v) delay)=(v.c && (v.a && v.b)) := by
    rw [alarm,(switches v).2.2,result,(secondRoute v).1,(secondRoute v).2.1,
      (secondRoute v).2.2.1,(secondRoute v).2.2.2]
    cases v.c <;> cases v.a <;> cases v.b <;> decide
  refine ⟨a,b,?_⟩
  have u : (∃ t≤delay,alarm (frame (fork v) t)=true) ↔
      alarm (fork v)=true ∨ alarm (frame (fork v) delay)=true := by
    constructor
    · rintro ⟨t,l,q⟩
      rcases show t=0 ∨ t=delay ∨ (0<t ∧ t<delay) by omega with g|g|g
      · left
        rw [g,Ruler.origin] at q
        exact q
      · right
        rw [g] at q
        exact q
      rw [alarm,(switches v).2.1 t g.1 g.2,Bool.false_and] at q
      exact False.elim (Bool.false_ne_true q)
    rintro (g|g)
    · exact ⟨0,Nat.zero_le _,by rw [Ruler.origin];exact g⟩
    exact ⟨delay,Nat.le_refl _,g⟩
  rw [u,a,b,Tri.verdict]
  rcases v with ⟨e,f,g⟩
  cases e <;> cases f <;> cases g <;> decide

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
