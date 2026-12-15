import Rule30.CompassQueueFlareOrbit

/-! The last zero exposes the one appended by the first command.
A one-cell change at this promotion delays the report. The comparison
with a zero at the same tape position is a separate ordinary orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
open Fast (Top Clock shape)
open CTS (next)
open Pulse (Word)
open Ruler (frame)

theorem observed (n m : Nat) (b : Bool) :
    Halts next target.marked (start (after m b)) ↔
      ∃ j,(clock n m b).RawReport [1,1,2] 1 j 0 :=
  (clock n m b).rawObserver (p:=target) (loaded ..) (w:=after m b) rfl

theorem exposed (n m : Nat) :
    let c := clock n m true
    (∀ t, c.RawMove [1,1,2] (c.row 0) t ↔ t=3) ∧
    c.State (next (start (after m true))) 3 ∧
    c.Mark 3 1 (c.row 3) ∧ c.parse (c.row 3) 3 (copies (m+1))=true := by
  let c := clock n m true
  have e : c.E+0=launch 0 (false::copies (m+1)) := rfl
  have g (t : Nat) : c.RawMove [1,1,2] (c.row 0) t ↔ t=3 := by
    rw [show [1,1,2]=shape program by rfl,c.rawMove (loaded n m true) e]
    simp [cost,production,skip,body]
  have a : c.State (next (start (after m true))) 3 := by
    exact ((c.rawTransition (loaded ..) (c.start (w:=after m true) rfl)).2 3 ((g _).mpr rfl)).2
  have s : c.E+3=launch 3 (copies (m+1)) := pop 0 false _
  exact ⟨g,a,(c.mark (p:=target) a).mp ⟨rfl,rfl⟩,(c.parsed s ..).mpr ⟨rfl,rfl⟩⟩

theorem contrast (n m : Nat) :
    let x := board n (after m true)
    let y := board n (false::false::false::true::copies m)
    Rightmost (run x 12) (run y 12) (site n+39) ∧
    run x 11 (site n+38)=true ∧ run x 12 (site n+39)=false ∧
    ¬rings y := by
  let w := false::false::false::true::copies m
  have h := retained n (after m true)
  have z := retained n w
  have u : upper w=0x142ebdd := by
    rw [upper,show w.take 3=[false,false,false] from rfl]
    decide +kernel
  have a := h.run 12 9
  have b := z.run 12 9
  have c := h.run 11 9
  rw [frame,payload,show site n+18+↑(9:Nat)+↑(12:Nat)=site n+39 by omega] at a
  rw [frame,u,show site n+18+↑(9:Nat)+↑(12:Nat)=site n+39 by omega] at b
  rw [frame,payload,show site n+18+↑(9:Nat)+↑(11:Nat)=site n+38 by omega] at c
  dsimp only
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [a,b];decide +kernel
  · intro i hi
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+18+↑(10:Nat)+↑k+↑(12:Nat) :=
      ⟨(i-(site n+40)).toNat,by omega⟩
    have r := ((h.run 12).higher 10) k
    have s := ((z.run 12).higher 10) k
    rw [frame,payload] at r
    rw [frame,u] at s
    rw [r,s,show (Watched.Control.Motion.Vault.Ray.walk
        (if true=true then 0x142e86e else 0x143b041) 12>>>10)=
        Watched.Control.Motion.Vault.Ray.walk 0x142ebdd 12>>>10 by decide +kernel]
  · rw [c];decide +kernel
  · rw [a];decide +kernel
  apply Rounds.silent (ready n w) (Rounds.initial n _)
  rw [fuel,u]
  decide +kernel

def edited (n m : Nat) :=
  Copy.flip (run (board n (after m true)) 12) (site n+39)

private def prior := 0x370093e9f4fc78

theorem predecessor (n m : Nat) : edited n m=run (Rounds.install n prior) 1 := by
  have a : Rounds.waits (fun y => y==0x3700c819f4fc78) 1 (fuel (after m true))=true := by
    rw [fuel,payload];decide +kernel
  obtain ⟨z,e,b,h,_⟩ := Rounds.through (ready n _) (Rounds.initial n _) a
  rw [beq_iff_eq] at e
  subst z
  have p := Rounds.armed n (y:=prior) (by decide)
  funext i
  rw [edited,Copy.flip,show 12=11*1+1 by decide,run_add]
  by_cases l : i<site n
  · rw [if_neg (by omega),(b.prefix 1 (by decide)).1 _ l,(p.prefix 1 (by decide)).1 _ l]
  obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+↑k := ⟨(i-site n).toNat,by omega⟩
  rw [Rounds.path b h (by decide : 1≤11) k,
    Rounds.path p (Rounds.initial n _) (by decide : 1≤11) k,
    show Rounds.walk prior 1=Rounds.walk 0x3700c819f4fc78 1 ^^^ 2^39 by decide +kernel,
    Nat.testBit_xor,Nat.testBit_two_pow]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

private theorem later {x : Row} {t u : Nat} (a : first x (t+u)) : first (run x t) u :=
  ⟨by rw [←run_add];exact a.1,fun j h => by rw [←run_add];exact a.2 _ (by omega)⟩

theorem difference (n m : Nat) :
    first (run (board n (after m true)) 12) (193+26*n) ∧
    first (edited n m) (545+26*n) := by
  rw [predecessor]
  constructor
  · apply later
    rw [show 12+(193+26*n)=205+26*n by omega]
    exact sent ..
  apply later
  rw [show 1+(545+26*n)=11*47+11+flightTime n by unfold flightTime;omega]
  exact Rounds.alarm (Rounds.armed n (y:=prior) (by decide)) (Rounds.initial n _) (by decide +kernel)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
