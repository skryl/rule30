import Rule30.TrackFlagGlideTest

/-! A fixed feature of the header authenticates shallow events.
At the first occupied scan position the previous three bits of the
same photograph are zero, which suffices at every deeper event. -/
namespace Rule30.TrackFlag.Glide
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def Anchor (p : CTS.Program) (a : Int) := ∀w u,∀j : Int,j∈[0,1,2] →
  (panel p).after ((Queue.code p).row w) u ((panel p).source+a)≠
    (panel p).after ((Queue.code p).row w) u ((panel p).source+a+1+j)

variable {p : CTS.Program} {w z : Word} {a : Int} {u i d e : Nat} {r : Bool}

theorem endBit (p : CTS.Program) : Anchor p (Queue.stop p-(panel p).source) := by
  intro w u j g
  have h : ∀l>Queue.stop p,((Queue.code p).row w) l=false := by
    intro l v
    rw [Queue.encoded]
    exact Queue.outside p w l (.inr v)
  have s := Four.edge p w true (P p*u)
  change (panel p).after ((Queue.code p).row w) u (Queue.stop p)=true at s
  have f : (panel p).after ((Queue.code p).row w) u (Queue.stop p+1+j)=false :=
    (Pulse.dark h _).2 _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at g;omega)
  rw [show (panel p).source+(Queue.stop p-(panel p).source)=Queue.stop p by omega,s,f]
  decide

theorem shallow (b : Anchor p a) (v : Event p e (P p*u) d) (l : d≤3)
    (h : signal p ((Queue.code p).row w) u=true) : signalAt a p ((Queue.code p).row w) u=true := by
  apply pass v h
  intro j g
  refine ⟨a+↑d,?_,?_⟩
  · simp only [offsets,List.mem_cons,List.not_mem_nil,or_false]
    omega
  have m := b w u j g
  unfold Queue.Panel.after Ruler.frame at m
  rw [v.dip.1,show (panel p).source+↑(P p*u:Nat)-↑d+(a+↑d)=
    (panel p).source+a+↑(P p*u:Nat) by omega,show (panel p).source+a+↑(P p*u:Nat)+1+j=
    (panel p).source+a+1+j+↑(P p*u:Nat) by omega]
  exact m

theorem earlier {k : Nat} (u : k<i) (r : Bool) :
    (panel p).after ((Queue.code p).row w) (day p z i r) (offset (panel p) k)=
      value p ((Queue.code p).row w) z k r := by
  rw [value,Queue.encoded,Queue.install,Queue.Panel.deck,day]
  exact same _ _ _ _ (by unfold slot;omega)

theorem deep (l : live p z i) (f : 3≤i)
    (h : signal p ((Queue.code p).row w) (day p z i r)=true)
    (zro : ∀j,j<i → value p ((Queue.code p).row w) z j r=false) :
    signalAt a p ((Queue.code p).row w) (day p z i r)=true := by
  have v := Event.photo z i r l
  apply pass v h
  intro j g
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  let k := (↑i-1-j).toNat
  have y : k<i := by unfold k;omega
  have low := (earlier (p:=p) (w:=w) (z:=z) y r).trans (zro k y)
  have bright := h
  rw [signal,position,strobe v] at bright
  refine ⟨0,by simp [offsets],?_⟩
  let t := P p*day p z i r
  have e : path p t=(panel p).source+↑t-↑(i+1:Nat) := v.dip.1
  have q : run ((Queue.code p).row w) t (path p t)=true := by
    rw [e,show (panel p).source+↑t-↑(i+1:Nat)=(panel p).source-↑(i+1:Nat)+↑t by omega]
    exact bright
  change run _ t (path p t+0)≠run _ t (path p t+0+1+j)
  rw [Int.add_zero,q,show path p t+1+j=offset (panel p) k+↑t by unfold k offset;omega]
  exact fun e => Bool.false_ne_true (low.symm.trans e.symm)

theorem beforeDay (l : live p z i) {k : Nat} (u : k<i) (r r' : Bool) :
    day p z k r<day p z i r' := by
  have q := ordered (show slot (panel p) z k+1≤slot (panel p) z i by unfold slot;omega)
  exact Nat.lt_trans (window l.2 k r).2 (Nat.lt_of_le_of_lt q (window l.2 i r').1)

end Rule30.TrackFlag.Glide
