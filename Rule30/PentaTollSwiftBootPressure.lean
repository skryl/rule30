import Rule30.PentaTollSwiftBootRaw
import Rule30.PentaTollSwiftPressure

/-! Necessary behavior of the fixed west after restart. An exact
copy on the long schedule forces infinitely many highs, arbitrarily
long silences and nonperiodic histories at three physical sites.
This applies even to a computation that halts immediately. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Short
open Eye (Changing Aperiodic)
open Literal (Token)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def readout (w : List Token) (k : Nat) := run (armed w) (417222*k) 4
def cycleLength := Nine.fixed.period/3

theorem positive : 0<cycleLength := by
  have := Nine.fixed.aligned
  have := Nine.fixed.pos
  unfold cycleLength
  omega

theorem masked {v : Nat → Bool}
    (h : Aperiodic (fun k => if listen k then v k else false)) :
    Aperiodic v := by
  intro t p l
  obtain ⟨j,b,g⟩ := h t (p*cycleLength) (Nat.mul_pos l positive)
  have e (n : Nat) : listen (j+n*cycleLength)=listen j := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.succ_mul,←Nat.add_assoc,cycleLength,shift];exact ih
  apply Classical.byContradiction
  intro bad
  have same (n : Nat) : v (j+p*n)=v j := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      have f : v (j+p*n+p)=v (j+p*n) :=
        Decidable.byContradiction (fun q => bad ⟨_,by omega,q⟩)
      exact f.trans ih
  exact g (by dsimp only;rw [e,same])

variable {w : List Token} {p : Two.CM.Table} {σ : Two.CM.State}

theorem same (h : Match w (armed w)) : readout w=voice (board w) :=
  funext (fun k=>(h k).trans (origin w k))

theorem busy (h : Match (encode p σ) (armed (encode p σ))) (t : Nat) :
    ∃k,t≤k ∧ readout (encode p σ) k=true := by
  let w := encode p σ
  let u := Nine.Repeat.unit (Triad.instanceFor p σ)
  have e := loaded w
  have o : (flow u (menu w) (board w)).Ordered :=
    fun k => ⟨_,(pipe h).fifo (Eye.begins _) (active e) k⟩
  rw [same h]
  exact o.lateOutput (consistent u _ e) (by exact Nat.zero_lt_succ _) t

theorem pauses (h : Match (encode p σ) (armed (encode p σ))) (t d : Nat) :
    ∃j,t≤j ∧ ∀i,i<d → readout (encode p σ) (j+i)=false := by
  obtain ⟨j,l,_,g⟩ := (pipe h).gaps (Eye.begins _) (active (loaded _)) t d
  rw [same h]
  exact ⟨3*j,by omega,fun i b => g i (by omega)⟩

theorem changing (h : Match (encode p σ) (armed (encode p σ))) :
    Aperiodic (readout (encode p σ)) :=
  Nine.Code.mismatch (busy h) (pauses h)

theorem pressure (h : Match (encode p σ) (armed (encode p σ))) :
    let x := armed (encode p σ)
    Changing x (-1) ∧ Changing x 4 ∧ Changing x 220 ∧
    (∀i : Int,-1≤i → Changing x i ∨ Changing x (i+1)) := by
  let w := encode p σ
  have a := changing h
  have v : Aperiodic (voice (board w)) := by rw [←same h];exact a
  have b : Changing (armed w) (-1) := by
    intro t r l
    obtain ⟨i,g,d⟩ := Nine.voiceChanging v (length*n w+t) r l
    refine ⟨i-length*n w,by omega,?_⟩
    dsimp only
    rw [restart,←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)]
    exact d
  refine ⟨b,a.unsample 0 0 417222 (by decide) (fun _ _ => rfl),?_,fun _ l=>b.pair l⟩
  have c : Aperiodic (fun k => run (armed w) (417222*k-344) 220) := by
    apply masked
    have e : readout w=(fun k=>if listen k then run (armed w) (417222*k-344) 220 else false) :=
      funext (register w)
    rw [←e]
    exact a
  exact c.unsample 0 344 417222 (by decide) (fun _ _ => rfl)

end Rule30.Penta.Toll.Swift.Hold.Boot.Short
