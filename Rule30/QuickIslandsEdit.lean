import Rule30.QuickIslandsRun
import Rule30.QuickIslandsRestEdit
import Rule30.QuickIslandsSwitchEdit

/-! One diagnostic edit of site 7, with no change to the
controller or the redundant register copy at site 9. -/
namespace Rule30.Quick.Islands
open Decade (packed Rail Schedule rewind)
open Seven.Mixer (Good)

def flip (u : Row) : Row := fun i => if i=7 then !(u i) else u i

theorem flip_packed (r : Rail) (x : Nat) :
    flip (packed r x)=packed r (x ^^^ 64) := by
  funext i
  by_cases l : i≤0
  · obtain ⟨k,rfl⟩ : ∃ k : Nat,i= -↑k := ⟨(-i).toNat,by omega⟩
    rw [flip,if_neg (by omega),Decade.west,Decade.west]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=1+↑k := ⟨(i-1).toNat,by omega⟩
  rw [flip,Decade.east,Decade.east,Nat.testBit_xor,show 64=2^6 by decide,Nat.testBit_two_pow]
  by_cases e : k=6
  · subst k;simp
  simp [e,show (1:Int)+↑k≠7 by omega,Ne.symm e]

variable {v : Bool} {r : Rail} {u : Row}

private theorem crossing {w : Bool} {n : Nat} {f : Schedule}
    (a : ∀ {x},Good v x → Quiet f n v w (x ^^^ 64))
    (h : State (rewind r f 0 n) v u) :
    Silent (flip u) n ∧ State r w (run (flip u) n) := by
  obtain ⟨x,g,rfl⟩ := h
  rw [flip_packed]
  have q := a g
  refine ⟨?_,_,q.next,q.legal.final r⟩
  intro t l
  change ¬(Seven.Mixer.mark false).fires (run (Decade.start r f n (x ^^^ 64)) t)
  rw [q.legal.run _ _ (by omega),Seven.Mixer.fires]
  exact q.clear _ l

theorem edited_idle (h : State (before idle r) v u) :
    Silent (flip u) 60 ∧ State r (!v) (run (flip u) 60) := by
  rw [idle,together,pair,together] at h
  obtain ⟨a,x⟩ := crossing (n:=15) (f:=rest) (v:=v) (w:=v) rest_edit h
  obtain ⟨b,y⟩ := pause x
  obtain ⟨c,z⟩ := both y
  rw [←run_add,←run_add] at z
  exact ⟨(a.add b).add c,z⟩

theorem edited_write (d : Bool) (h : State (before (start d) r) v u) :
    Silent (flip u) 60 ∧ State r ((!v) ^^ d) (run (flip u) 60) := by
  cases d
  · rw [Bool.xor_false];exact edited_idle h
  change State (before (chain latch passive) r) v u at h
  rw [together] at h
  obtain ⟨a,x⟩ := crossing (n:=45) (f:=switch) (v:=v) (w:=!v) switch_edit h
  obtain ⟨b,y⟩ := pause x
  rw [←run_add] at y
  rw [Bool.xor_true]
  exact ⟨a.add b,y⟩

theorem post {b : Bool} (s : Silent u 60)
    (h : State (before (chain (test b) idle) r) v (run u 60)) :
    State r (v ^^ b) (run u 240) ∧
    (∀ t<240,watch.fires (run u t) ↔ b=true ∧ v=false ∧ t=77) := by
  rw [together] at h
  obtain ⟨a,y⟩ := probe b h
  obtain ⟨z,e⟩ := still y
  rw [←run_add,←run_add] at e
  refine ⟨e,?_⟩
  intro t l
  by_cases m : t<60
  · exact iff_of_false (s _ m) (by omega)
  by_cases n : t<180
  · rw [show t=60+(t-60) by omega,run_add,a _ (by omega)]
    rw [show t-60=17 ↔ 60+(t-60)=77 by omega]
  refine iff_of_false ?_ (by omega)
  rw [show t=60+120+(t-180) by omega,run_add,run_add]
  exact z _ (by omega)

theorem edited_tick {P : Plan} {i : Nat} (h : State (rail P i) v u) :
    State (rail P (i+1)) ((P i).next (!v)) (run (flip u) 240) ∧
    (∀ t<240,watch.fires (run (flip u) t) ↔ (P i).report (!v)=true ∧ t=77) ∧
    run (flip u) 60 7=((!v) ^^ (P i).first) := by
  rw [unroll,Op.west,phase,together] at h
  obtain ⟨a,x⟩ := edited_write _ h
  have y := post a x
  refine ⟨y.1,?_,x.read.1⟩
  intro t l
  rw [y.2 _ l,Op.report,Bool.and_eq_true,and_assoc]
  cases ((!v) ^^ (P i).first) <;> simp

/-- At offset 60 of a silent write the output reaches site 7.
Changing that newly written site has the same effect at the
next slot as changing the bit before the write. -/
theorem edit_output {P : Plan} {i : Nat} (h : State (rail P i) v u)
    (q : (P i).second=false) :
    let y := flip (run u 60)
    Silent y 180 ∧ State (rail P (i+1)) (!((P i).next v)) (run y 180) := by
  rw [unroll,Op.west,phase,together] at h
  have x := (write _ h).2
  rw [q,test,if_neg (by decide),together,together] at x
  obtain ⟨a,w⟩ := edited_idle x
  obtain ⟨b,g⟩ := still w
  obtain ⟨c,y⟩ := still g
  rw [←run_add,←run_add] at y
  rw [Op.next,q,Bool.xor_false]
  dsimp only
  change Silent _ (60+(60+60)) ∧ State _ _ (run _ (60+(60+60)))
  exact ⟨a.add (b.add c),y⟩

end Rule30.Quick.Islands
