import Rule30.CompassGrowthCounterSealSim

/-!
A small diagnostic cone cut from the real terminal computation.
Translate by thirteen cells per station. At the arming time the
same receiver is now at site 13 and admits a 26-tick diagnostic.
No assertion about the translated detector before arming is needed.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
open Queue.Flare (Socket terminal)
open Stop.Wave (back pad previous)

namespace Board
variable (b : Board)

def near (t : Nat) := PhaseReader.atSite (run b.seed t) (13*↑b.station)

theorem near_run (t n : Nat) : run (b.near t) n=b.near (t+n) := by
  funext i
  rw [near,PhaseReader.shift,near,PhaseReader.atSite,run_add]

theorem short : Socket (b.near b.delay) 0 := by
  apply Stop.Wave.below (Stop.socket 0 0)
  intro i hi
  rw [near,PhaseReader.atSite,b.restored.1,destination,Stop.seed]
  change i<13 at hi
  have e : Stop.left b.station=6+13*↑b.station := rfl
  have y : Stop.left (0+0)=6 := by decide
  have z : terminal b.station=13+13*↑b.station := by
    unfold terminal Queue.Flare.gate;omega
  rw [e,y,z,if_pos (by omega : 13*↑b.station+i<13+13*↑b.station),if_pos (show i<terminal (0+0) from hi),
    show 13*↑b.station+i-(6+13*↑b.station)=i-6 by omega]
  simp only [show 13*↑b.station+i<6+13*↑b.station ↔ i<6 by omega]

theorem local_value : b.near b.delay 13=b.result := by
  rw [near,PhaseReader.atSite,b.restored.1,
    show 13*↑b.station+13=b.target by
      unfold target Queue.Flare.terminal Queue.Flare.gate;omega,b.received]
  rfl

theorem diagnostic :
    Stop.detector.eventually (b.near b.delay) ↔ Stop.detector.eventually b.seed := by
  rw [Seal.event b.short,b.exact]
  change b.near b.delay 13=false ↔ b.result=false
  rw [b.local_value]

theorem diagnostic_first (h : b.result=false) :
    Stop.detector.fires (run (b.near b.delay) 26) ∧
      ∀ t<26, ¬Stop.detector.fires (run (b.near b.delay) t) := by
  have e := b.short.sent (b.local_value.trans h)
  exact ⟨(Stop.fires _).mpr e.1,fun t ht g => e.2 t ht ((Stop.fires _).mp g)⟩

theorem near_pad (n : Nat) (l : 0<n) :
    pad n=b.near b.delay (13-↑n) := by
  have a := b.ready n l
  rw [onRay,PhaseReader.atSite,offset,edge] at a
  rw [near,PhaseReader.atSite,a]
  congr 1
  unfold target Queue.Flare.terminal Queue.Flare.gate
  omega

end Board

def strip : Nat → Bool
  | 0 | 1 => false
  | n+2 => back false false pad n

def localRow (x : Row) (d : Nat) : Row := fun i =>
  if i<13 then back (x (-↑d)) (x (-↑d+1)) strip (13-i).toNat
  else x (i-13-↑d)

namespace Board
variable (b : Board)

theorem near_strip (n : Nat) (l : 0<n) :
    strip n=(b.extend false).near b.delay (14-↑n) := by
  let y := b.extend false
  let z := y.near b.delay
  obtain ⟨h,g,_⟩ := b.socket false
  have a : z 12=false := by
    change run y.seed b.delay (13*↑y.station+12)=_
    rw [show 13*↑y.station+12=y.target-1 by
      unfold target Queue.Flare.terminal Queue.Flare.gate;omega];exact h
  have c : z (12+1)=false := by
    change run y.seed b.delay (13*↑y.station+(12+1))=_
    rw [show 13*↑y.station+(12+1)=y.target by
      unfold target Queue.Flare.terminal Queue.Flare.gate;omega];exact g
  match n with
  | 0 => omega
  | 1 => exact c.symm
  | k+2 =>
    rw [strip,show (14:Int)-↑(k+2:Nat)=12-↑k by omega]
    apply previous a c _ k
    intro j hj
    change pad j=run (y.near b.delay) 1 (12-↑j+↑(1:Nat))
    rw [near_run,show (12:Int)-↑j+↑(1:Nat)=13-↑j by omega]
    exact y.near_pad j hj

theorem slice {t : Nat} (e : t+1=b.delay) :
    (b.extend false).near t=localRow (Ruler.frame b.x t) b.depth := by
  let y := b.extend false
  let z := y.near t
  have upper (i : Int) (l : 13≤i) : z i=Ruler.frame b.x t (i-13-↑b.depth) := by
    have a := b.inherited false t (i-13-↑b.depth) (by omega)
    have w : y.offset+↑t=13*↑y.station+13+↑b.depth := by
      rw [offset,edge,target,Queue.Flare.terminal,Queue.Flare.gate]
      change (6:Int)+13*↑y.station+7+↑(b.depth+2:Nat)-↑(b.delay+1:Nat)+↑t=_
      omega
    change run y.seed t (y.offset+↑t+(i-13-↑b.depth))=_ at a
    rw [w,show 13*↑y.station+13+↑b.depth+(i-13-↑b.depth)=13*↑y.station+i by omega] at a
    exact a
  funext i
  rw [localRow]
  split
  · rename_i l
    have a := upper 13 (Int.le_refl _)
    have c := upper (13+1) (by decide)
    rw [show (13:Int)-13-↑b.depth= -↑b.depth by omega] at a
    rw [show (13:Int)+1-13-↑b.depth= -↑b.depth+1 by omega] at c
    have s : ∀ n : Nat,0<n → strip n=Ruler.frame z 1 (13-↑n) := by
      intro n hn
      change strip n=run (y.near t) 1 (13-↑n+↑(1:Nat))
      rw [near_run,e,show (13:Int)-↑n+↑(1:Nat)=14-↑n by omega]
      exact b.near_strip n hn
    rw [previous a c s,show (13:Int)-↑(13-i).toNat=i by omega]
  exact upper i (by omega)

end Board
end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Table.Stored.Seal
