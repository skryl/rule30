import Rule30.TrackSpoolDuoPathMarkLine

/-! The two sections of a strip after a retained-marker edit.
All fields through the chosen token are unaltered. Every later
slot receives the opposite high state, including the seam. -/
namespace Rule30.TrackSpool.Duo.Twins.Path.Mark
open DoubleRelay.Bobbin Track
open HiddenTile.Ivy.Fifo (Word)
open Weave.Counter (Program)
open Quad (Q code Live)
open Quad.Cut (Changed)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {j k e : Nat} {x : Row} {z : Int} {d : Q} {w : Word}

theorem prior (h : Live x (Quad.date (e+1)) (z-↑k) d w) (l : w.length≤j) :
    Slice (Strike.edited x z e (k+j)) (Quad.date (e+1)) (z-↑k) d w := by
  intro i b
  have m : z-↑(k+j:Nat)<z-↑k-↑i := by omega
  rw [Strike.untouched m]
  exact Quad.peek h b

variable {n : Nat} {p : Program (Fin n)} {q : Fin n}
    {g : Bool} {l v : Tape n} {t : Sym (Cell n)} {i : Nat}

theorem posterior (a : Ready p q x z (l++v))
    (h : Changed true zero (record p q g l) i (scan (gateAt p q g) zero l))
    (s : i<(record p q g l).length) :
    let m := (l++v).length
    let y := Hit.trial p q g (l++v) x z i
    Slice y (date p q m 2) (seam p q g z m l.length)
      (Pair.changed (scan (gateAt p q g) zero l)) (record p q g v) := by
  have b : record p q g (l++v)=record p q g l++record p q g v := by
    rw [record,strip,List.flatMap_append];rfl
  obtain ⟨u,h₀⟩ := Hit.shape p q g (l++v)
  rw [b,←List.append_assoc] at h₀
  have f := a.layout
  have t₀ := measure p q (l++v)
  rw [h₀,List.length_append,Cross.collect] at f
  rw [h₀,List.length_append] at t₀
  have c := (List.append_inj f (Cross.length _ _ _ _)).1
  have r := Hit.probe a.east c (e:=extent p q (l++v).length+1) (by omega)
    (Hit.entrance p q g (l++v)) (carryOut _ _ _ _ _) h s
  intro m y j y₀
  have out := r j y₀
  rw [record,total] at out
  rw [seam,Duo.finish,Hit.anchor p q g (l++v)]
  exact out

theorem preceding (a : Ready p q x z ((l++[t])++v)) (g : Bool) :
    let A := Twin.symbols n
    let r := radius p q
    let w := (l++[t])++v
    let m := w.length
    let j := date p q m 2
    let s := atStrip p q g z m
    let y := Hit.trial p q g w x z (index A r l.length)
    Slice y j s zero (record p q g l ++ Slice.paints A r t) := by
  let A := Twin.symbols n
  let r := radius p q
  let w := (l++[t])++v
  have d := a.live 2 g
  have f : record p q g w=(record p q g l ++ Slice.paints A r t) ++
      (gate (gateAt p q g t)++record p q g v) := by
    simp only [w,record,strip,List.flatMap_append,List.flatMap_singleton,unit,Slice.paints,
      A,r,List.append_assoc]
  rw [f,Hit.anchor p q g] at d
  have b := Quad.head d
  have s : (record p q g l ++ Slice.paints A r t).length≤index A r l.length := by
    rw [List.length_append,record,total,Slice.paints,fieldWidth,List.length_range,index,offset]
    dsimp only [A,r]
    omega
  dsimp only
  rw [Hit.anchor p q g]
  exact prior (e:=extent p q w.length+1) b s

end Rule30.TrackSpool.Duo.Twins.Path.Mark
