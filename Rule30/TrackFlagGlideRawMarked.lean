import Rule30.TrackFlagGlideRawLens

/-! At every needed event the new stencil distinguishes the true
motion from each other permitted displacement. The shallow cases
use a fixed 01111 word and the deep cases use prior blank cells. -/
namespace Rule30.TrackFlag.Glide.Raw
open Rotor.Front.Pair.Compass
open Queue (panel)
open TrackPairRead
open TrackPairRead.Serial
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 2300000

def picked (p : CTS.Program) (x : Row) (u : Nat) := (message p x (P p*u)).isSome

variable {p : CTS.Program} {e d u i : Nat} {w z : Word} {b : Bool}

theorem stripe (h : Starts p) (w : Word) (u : Nat) (j : Int) (l : 1≤j) (k : j≤4) :
    (panel p).after ((Queue.code p).row w) u 0≠(panel p).after ((Queue.code p).row w) u j := by
  by_cases z : j=4
  · have a : (panel p).e.seed 0=true := by
      change HeadSplit.header (Queue.data p).length (Watched.pack (Queue.data p)) 0=true
      rw [HeadSplit.header,if_pos (.inl rfl)]
    have f : (panel p).e.seed 2=true := lead h 1 (by decide)
    have d : (panel p).e.seed 4=false := lead h 3 (by decide)
    have e : (panel p).e.seed 5=true := lead h 4 (by decide)
    rw [z,fixedHeader _ _ _ _ (by decide),fixedHeader _ _ _ _ (by decide)]
    simp [localRule,a,f,d,e]
  have q := localAnchor h w u (j-1) (by simp only [List.mem_cons,List.not_mem_nil,or_false];omega)
  rwa [show (panel p).source+2=(0:Int) from rfl,show (0:Int)+1+(j-1)=j by omega] at q

theorem subset (h : picked p ((Queue.code p).row w) u=true) :
    signal p ((Queue.code p).row w) u=true := by
  rw [picked,Option.isSome_iff_exists] at h
  obtain ⟨r,h⟩ := h
  obtain ⟨a,m,v⟩ := event h
  have f := (sound v.positive h).1
  rw [(location v).1] at f
  rw [signal,position,strobe v,show (panel p).P=P p by rfl,
    show (panel p).source-↑m+↑(P p*u:Nat)=(panel p).source+↑(P p*u:Nat)-↑m by omega]
  exact f

theorem distinct (v : Event p e (P p*u) d)
    (g : signal p ((Queue.code p).row w) u=true)
    (a n : Nat) (l : a≤5) (bnd : 3≤n) (q : 2≤velocity p (P p*u)+↑n)
    (diff : ∀z : Int,1≤z → z≤↑n →
      let t := P p*u
      let x := (Queue.code p).row w
      run x t (path p t+↑a)≠run x t (path p t+↑a+z)) :
    picked p ((Queue.code p).row w) u=true := by
  let t := P p*u
  have m := pulseTag v
  apply emits v.positive _ m
  · intro j k b
    simp only [symbols,moves,List.mem_cons,List.not_mem_nil,or_false] at k m
    have f : velocity p t=path p t-path p (t-1) := rfl
    change 2≤velocity p t+↑n at q
    change velocity p t=_ at f
    change velocity p t= -2 ∨ velocity p t= -1 ∨ velocity p t=1 at m
    change j≠velocity p t at b
    by_cases z : velocity p t<j
    · refine ⟨a,by omega,?_⟩
      have y := diff (j-velocity p t) (by omega) (by omega)
      rw [show path p (P p*u-1)+(j+↑a)=path p (P p*u)+↑a+(j-velocity p t) by unfold t at *;omega]
      exact y
    let r := (↑a+velocity p t-j).toNat
    refine ⟨r,by unfold r;omega,?_⟩
    have y := diff (velocity p t-j) (by omega) (by omega)
    rw [show path p (P p*u-1)+(j+↑r)=path p (P p*u)+↑a by unfold r t at *;omega,
      show path p (P p*u)+↑r=path p (P p*u)+↑a+(velocity p t-j) by unfold r;omega]
    exact Ne.symm y
  rw [signal,position,strobe v] at g
  rw [(location v).1,show (panel p).source+↑(P p*u:Nat)-↑d=(panel p).source-↑d+↑(P p*u:Nat) by omega]
  exact g

theorem shallow (h : Starts p) (v : Event p e (P p*u) d) (l : d≤3)
    (g : signal p ((Queue.code p).row w) u=true) :
    picked p ((Queue.code p).row w) u=true := by
  apply distinct v g (d+2) 4 (by omega) (by decide) (by rw [stepAt v];have := less p (P p*u);omega)
  intro j y z
  dsimp only
  have a := stripe h w u j y z
  unfold Queue.Panel.after Ruler.frame at a
  have loc := (location v).1
  have r : (panel p).source=(-2:Int) := rfl
  rw [show path p (P p*u)+↑(d+2:Nat)=0+↑(P p*u:Nat) by omega,
    show (0:Int)+↑(P p*u:Nat)+j=j+↑(P p*u:Nat) by omega]
  exact a

theorem deep (l : live p z i) (f : 3≤i)
    (h : signal p ((Queue.code p).row w) (day p z i b)=true)
    (zro : ∀j,j<i → value p ((Queue.code p).row w) z j b=false) :
    picked p ((Queue.code p).row w) (day p z i b)=true := by
  have v := Event.photo z i b l
  apply distinct v h 0 3 (by decide) (by decide) (by rw [stepAt v,photo];cases b <;> decide)
  intro j y a
  dsimp only
  let k := (↑i-j).toNat
  have r : k<i := by unfold k;omega
  have low := (earlier (p:=p) (w:=w) (z:=z) r b).trans (zro k r)
  rw [signal,position,strobe v] at h
  let t := P p*day p z i b
  have e : path p t=(panel p).source+↑t-↑(i+1:Nat) := (location v).1
  have q : run ((Queue.code p).row w) t (path p t)=true := by
    rw [e,show (panel p).source+↑t-↑(i+1:Nat)=(panel p).source-↑(i+1:Nat)+↑t by omega]
    exact h
  simp only [Int.natCast_zero,Int.add_zero]
  change run _ t (path p t)≠run _ t (path p t+j)
  rw [q,show path p t+j=offset (panel p) k+↑t by unfold k offset;omega]
  exact fun d => Bool.false_ne_true (low.symm.trans d.symm)

end Rule30.TrackFlag.Glide.Raw
