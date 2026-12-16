import Rule30.CopperLoopClock

/-! The last step of preparation. At one tick before contact the
strips differ only at 30. The two possible local histories give
the two certified packet stocks. -/
namespace Rule30.Copper.Loop
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Ruler (frame)
open DoubleTape (Returns)
open QueueVeto.Generated (rank ref anchor delay distance offset empty nonzero calm)

variable (q : Setup) (b : Bool)

def mature := run (start q b) (span q)

theorem lastRow (i : Int) (l : -269≤i) :
    mature q false i=(mature q true i ^^ decide (i=30)) := by
  have u (v : Bool) : mature q v i=start q v (i-↑(span q)) := by
    have a := returns q v (i-↑(span q)) (by unfold ray date;omega)
    rw [frame,Int.sub_add_cancel] at a
    exact a
  rw [u,u,oneCell]
  simp only [show i-↑(span q)=ray q ↔ i=30 by unfold ray date;omega]

theorem leading (i : Int) (l : 31≤i) : mature q b i=tail q.k i := by
  let t := delay q.k-1+shift q.k
  have r : entry q+t=span q := by
    have z := sum q
    unfold t
    unfold date lag delay at *
    omega
  have a : mature q b i=run (medium q) t i := by
    rw [mature,←r,run_add]
    apply light_cone
    intro j u _
    apply exposed q b j
    rw [position,ray,date]
    omega
  rw [a,medium,evolve];rfl

private theorem localTriple : ∀ a b c p d : Bool,
    (p=false → d=false) →
    localRule a b c=true → localRule b c p=(!p) → localRule c p d=true →
    localRule a b (!c)=p ∧ localRule b (!c) p=false ∧ localRule (!c) p d=false := by
  intro a b c p d
  cases a <;> cases b <;> cases c <;> cases p <;> cases d <;> decide +kernel

private theorem testedWord (k : Nat) :
    plate k true 29=true ∧ plate k true 30=(!(direct k)) ∧
    plate k false 29=direct k ∧ plate k false 30=false := by
  unfold plate word
  simp only [if_pos (by decide : (29:Int)≤31),if_pos (by decide : (30:Int)≤31)]
  cases e : direct k <;> decide +kernel

theorem lastStep : step (mature q b)=run (start q b) (date q) := by
  rw [mature,date,run]

theorem steady : step (mature q true)=plate q.k true := by
  rw [lastStep,idle,restored]

theorem triggered :
    step (mature q false) 29=direct q.k ∧ step (mature q false) 30=false ∧
    step (mature q false) 31=false := by
  have rq : step (mature q true)=plate q.k true := by
    exact steady q
  obtain ⟨a,c,_⟩ := testedWord q.k
  have u := polarity q.k true
  rw [←rq,step] at a c u
  have f : mature q true 31=direct q.k := (leading q true _ (by decide)).trans (selected q.k)
  have y : mature q true 31=false → mature q true 32=false := by
    intro h
    rw [leading q true _ (by decide),stripped q.k (f.symm.trans h) _ (by decide) (by decide)]
  have n := localTriple (mature q true 28) (mature q true 29) (mature q true 30)
    (mature q true 31) (mature q true 32) y a (c.trans (congrArg Bool.not f.symm)) u
  have z (i : Int) (l : -269≤i) (h : i≠30) : mature q false i=mature q true i := by
    rw [lastRow _ _ l,decide_eq_false h,Bool.xor_false]
  have m : mature q false 30=(!mature q true 30) := by
    rw [lastRow _ _ (by decide),decide_eq_true rfl,Bool.xor_true]
  change localRule (mature q false 28) (mature q false 29) (mature q false 30)=_ ∧
    localRule (mature q false 29) (mature q false 30) (mature q false 31)=_ ∧
    localRule (mature q false 30) (mature q false 31) (mature q false 32)=_
  rw [z _ (by decide) (by decide),z 29 (by decide) (by decide),m,
    z 31 (by decide) (by decide),z 32 (by decide) (by decide),←f]
  exact n

theorem otherSites (k : Nat) (i : Int) (e : i<29 ∨ 31<i) :
    plate k false i=plate k true i := by
  by_cases g : 31<i
  · rw [upperPart _ _ _ g,upperPart _ _ _ g]
  by_cases h : i≤0
  · obtain ⟨j,rfl⟩ : ∃ j : Nat,i=0-↑j := ⟨(-i).toNat,by omega⟩
    rw [floor,floor]
  have a : ∀ p : Bool, ∀ j : Fin 28,
      (if p then Coupler.key false else 0x08e86cc7).testBit j.val=
      (if p then Coupler.key true else 0x78e86cc7).testBit j.val := by decide +kernel
  rw [plate,if_pos (by omega),plate,if_pos (by omega),lay,lay,if_neg h,if_neg h,word,word]
  exact a (direct k) ⟨(i-0-1).toNat,by omega⟩

theorem atRank (i : Int) (l : -268≤i) :
    run (start q b) (date q) i=plate q.k b i := by
  cases b
  case true => rw [idle,restored]
  rw [←lastStep]
  by_cases e : i<29 ∨ 31<i
  · have z (j : Int) (h : -269≤j) (r : j≠30) : mature q false j=mature q true j := by
      rw [lastRow _ _ h,decide_eq_false r,Bool.xor_false]
    rw [step,z _ (by omega) (by omega),z i (by omega) (by omega),z (i+1) (by omega) (by omega),
      otherSites _ _ e]
    exact congrFun (steady q) _
  obtain ⟨a,c,u⟩ := triggered q
  obtain ⟨_,_,g,r⟩ := testedWord q.k
  rcases (show i=29 ∨ i=30 ∨ i=31 by omega) with rfl|rfl|rfl
  · exact a.trans g.symm
  · exact c.trans r.symm
  exact u.trans (polarity _ _).symm

theorem reading : run (start q b) (date q) 31=b := by
  rw [atRank q b 31 (by decide),polarity]

end Rule30.Copper.Loop
