import Rule30.QueueVetoFuseTrackReverseSpeed

/-! The maximum westward speed of an inverse Flare boundary is
26/3 in physical sites per tick. A small phase potential controls
the initial and final slack. -/
namespace Rule30.QueueVeto.FuseTrack.Reverse
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short invert invert_ok)
set_option maxRecDepth 8192
set_option Elab.async false

def loss (p : Int) := ((0x106731483398a41a9283990731483398a419483398a41b9ac5a928398a41ad4941cc520d28398a41b58b52507339ac5a928398a41a5073737ace2f6ad2728c1ee6b16a4a0e6290641948352507320e62907183dcd62d4941cc5:Nat) >>> (5*(p%143).toNat))%32
def fare (p : Int) := ((0xa12a23e70c96264068a0e1008000005880a08000000000000141000000000012e44584fde396ccd82d549d2213c6cc15243c6090c0c00000345070804000004068a0e100800000000012a3c482f9db86ac97ac52991a03a68b9422385880a08000000000000000000804000000c000000004f992634380f5d3768c572b:Nat) >>> (7*(p%143).toNat))%128
def prev (p : Int) := p-39-↑(loss p)
def blank (p : Int) : Panel := ⟨p,0,0,loss p⟩

set_option maxHeartbeats 8000000 in
theorem fieldTable : ∀ j : Fin 143,
    let p : Int := ↑j.val
    Valid (blank p) (blank (prev p)) ∧ fare p≤79 ∧
      3*loss p+fare (prev p)≤26+fare p := by decide +kernel

variable {x : Row} {a p : Int} {t : Nat}

theorem backward (h : Base (step x) a p) :
    ∃ b q,Base x b q ∧ 3*(a-b)+↑(fare q)≤26+↑(fare p) ∧ fare p≤79 := by
  let j : Fin 143 := ⟨(p%143).toNat,by omega⟩
  let k := (↑j.val:Int)
  have z : k=p%143 := by dsimp [k,j];omega
  have u : Fits (step x) a (blank k) := by
    intro i v
    change i<a+↑(0:Nat) at v
    rw [Rim.model,if_pos (by omega),h _ (by omega)]
    exact same (by change _=(k+_)%143;omega)
  obtain ⟨g,b,c⟩ := fieldTable j
  have e : fare p=fare k := by rw [fare,fare,show k%143=p%143 by omega]
  refine ⟨a-↑(loss k),prev k,(u.previous g).base,?_,?_⟩
  · rw [e];change 3*loss k+fare (prev k)≤26+fare k at c;omega
  rw [e];exact b

theorem covered (h : Base (run x t) a p) :
    ∃ b q,Base x b q ∧ 3*(a-b)+↑(fare q)≤26*↑t+↑(fare p) := by
  induction t generalizing a p with
  | zero => exact ⟨a,p,h,by omega⟩
  | succ t ih =>
    obtain ⟨c,r,f,d,_⟩ := backward h
    obtain ⟨b,q,g,l⟩ := ih f
    exact ⟨b,q,g,by omega⟩

theorem speed (h : Base (run x t) a p) (w : 0<t) :
    ∃ b q,Base x b q ∧ 3*(a-b)≤26*↑t+79 := by
  obtain ⟨b,q,g,l⟩ := covered h
  have z : fare p≤79 := by
    cases t with
    | zero => omega
    | succ t => obtain ⟨_,_,_,_,r⟩ := backward h;exact r
  exact ⟨b,q,g,by omega⟩

end Rule30.QueueVeto.FuseTrack.Reverse
