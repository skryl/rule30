import Rule30.CompassBellApertureSevenSoundPortRivetOctaveCode

/-! Each generated datum appears as the next live control.
One tick later the same site carries its reversed occupancy
flag and four nearby cells carry the appended zeros. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Octave
open Compass.Pulse (Word)
open Center.Reverse renaming word → window

def rest (m : Nat) (v : Word) := v.map Rail.toggle ++ pad m ++ [Rail.toggle true]
def output (x : Row) (m : Int) : Word :=
  if x (m-2) then [] else [x (m-11),x (m-8),x (m-6),x (m-4)]

variable {w u v : Word} {i m : Nat} {x : Row} {d : Bool} {b : Int}

theorem plate (a : Rail.Ready x b (Rail.toggle d)) :
    x (b-2)=d ∧ x (b-1)=false ∧
    run x 1 (b-2)=(!d) ∧ output (run x 1) b=spent bits d := by
  have l : x (b-2)=d := congrArg Prod.fst a.controls
  have r : x (b-1)=false := congrArg Prod.snd a.controls
  have z : x (b-3)=true := by
    have t := Center.word_bit x (b-14) (show 11<14 by decide)
    rw [a,show b-14+↑(11:Nat)=b-3 by omega] at t
    rw [←t];cases d <;> decide +kernel
  have e : run x 1 (b-2)=(!d) := by
    rw [run,run,Rule30.step,show b-2-1=b-3 by omega,show b-2+1=b-1 by omega,l,r,z]
    cases d <;> rfl
  refine ⟨l,r,e,?_⟩
  have q (i : Nat) (s : i<12) := Cable.Dual.Guard.reading x (b-14) 1
    (show i+2*1<14 by omega)
  rw [output,e,show b-11=b-14+↑(1:Nat)+↑(2:Nat) by omega,
    show b-8=b-14+↑(1:Nat)+↑(5:Nat) by omega,show b-6=b-14+↑(1:Nat)+↑(7:Nat) by omega,
    show b-4=b-14+↑(1:Nat)+↑(9:Nat) by omega,←q 2 (by decide),←q 5 (by decide),
    ←q 7 (by decide),←q 9 (by decide),a]
  cases d <;> decide +kernel

theorem splitOps (e : w=u++d::v) :
    ops w=frontOps w.length u++Rail.toggle d::rest w.length v := by
  subst w
  simp [ops,through,frontOps,rest,List.append_assoc]

theorem atDatum (e : w=u++d::v) (g : x (origin w.length)=true) :
    let z:=run (mount w x) (writeAt w.length u.length)
    let b:=place w.length u.length
    Rail.Ready z b (Rail.toggle d) ∧ z b=datum u ∧ run z 8 (b-6)=datum (u++[d]) := by
  have a := Rail.readout (frontOps w.length u) (rest w.length v) (Rail.toggle d)
    (origin w.length) (Rail.finish (length w.length) 0) x
  have q : Rail.ticks (frontOps w.length u)=writeAt w.length u.length := by
    rw [Rail.ticks,frontOpsLength];unfold writeAt start;omega
  rw [←splitOps e,q,g,frontOpsData] at a
  have h : mount w x=Rail.board (ops w) (origin w.length) (Rail.finish (length w.length) 0) x := by
    rw [mount,Rail.install,(lengths w).2.1];rfl
  have p : Rail.station (origin w.length) (frontOps w.length u)=place w.length u.length := by
    rw [Rail.station,frontOpsLength];rfl
  rw [←h,p] at a
  have c := a.1.value
  rw [a.2] at c
  have b : Rail.act (Rail.toggle d) (datum u)=datum (u++[d]) := by
    rw [←frontOpsData 0,←frontOpsData 0,frontOps,frontOps,List.map_append,
      ←List.append_assoc,Rail.append _ (List.map Rail.toggle [d])]
    rfl
  rw [b] at c
  exact ⟨a.1,a.2,c⟩

theorem decompose (l : i<w.length) : w=w.take i++w[i]::w.drop (i+1) := by
  rw [←List.drop_eq_getElem_cons l,List.take_append_drop]

theorem writesAt (g : x (origin w.length)=true) (l : i<w.length) :
    let y:=mount w x
    let t:=writeAt w.length i
    let b:=place w.length i
    run y t (b-2)=w[i] ∧ run y t (b-1)=false ∧
    run y (t+1) (b-2)=(!w[i]) ∧ output (run y (t+1)) b=spent bits w[i] ∧
    run y t b=datum (w.take i) ∧ run y (t+8) (b-6)=datum (w.take (i+1)) := by
  have a := atDatum (decompose l) g
  dsimp only at a
  rw [List.length_take,Nat.min_eq_left (by omega),←List.take_succ_eq_append_getElem l] at a
  obtain ⟨q,r,c,b⟩ := plate a.1
  dsimp only
  rw [run_add _ _ 1,run_add _ _ 8]
  exact ⟨q,r,c,b,a.2⟩

end Octave

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
