import Rule30.CopperCadenceOrigin

/-! Recover the entire continuation from literal tape cells and the branch from one calibrated contact ray in the initial row. -/
namespace Rule30.Copper.Cadence
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
open Chant (K wait seedTape extra delta)
open Track (Triple High)
open Track.Latch (Emitter)
set_option Elab.async false
set_option maxRecDepth 4096

variable (P : Word) (n : Nat) (z : Word) (b : Bool)

def code := Chant.install (fun v => rig P n v.tail)
  (fun v => input n v.tail (v.headD false))

theorem mounted : (code P n).row (b::z)=row P n z b := by
  rw [code,Chant.unwrap,List.tail_cons,List.headD_cons]
  exact Chant.installed (rig P n z) (input n z b)

def pin (q : Socket) := q.ray-Chant.base q

def decode (q : Socket) (x : Row) :=
  decide (x (pin q)=q.original seedTape q.ray)

theorem rawPin {q : Socket} {v : Word}
    (r : Rightmost (Chant.seed q v) (Chant.seed q seedTape) q.ray) :
    decode q (Chant.board q seedTape)=true ∧ decode q (Chant.board q v)=false := by
  have e := r.1
  rw [Chant.rail _ _ _ (Int.le_refl _),Chant.rail _ _ _ (Int.le_refl _)] at e
  rw [decode,decode,Chant.board,Chant.board,pin,place,place,
    show Chant.base q+(q.ray-Chant.base q)=q.ray by omega,
    Chant.rail _ _ _ (Int.le_refl _),Chant.rail _ _ _ (Int.le_refl _),
    decide_eq_true rfl,decide_eq_false e]
  exact ⟨rfl,rfl⟩

theorem literal : decode (rig P n z) (row P n z b)=b := by
  cases b
  · exact (rawPin (raised P n z)).2
  exact (rawPin (raised P n z)).1

def bodyAt (k : Nat) (q : Socket) (x : Row) :=
  extract x (-Chant.base q) (header P+n+1) k

theorem saved : bodyAt P n z.length (rig P n z) (row P n z b)=z := by
  let q := rig P n z
  have a : extract (row P n z b) (-Chant.base q) (header P)
      (marker n z).length=marker n z := stored P n z b
  unfold bodyAt extract
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i _ l
  have e : n+1+i<(marker n z).length := by simp [marker];omega
  have h : (extract (row P n z b) (-Chant.base q) (header P) (marker n z).length)[n+1+i]?=
      (marker n z)[n+1+i]? := congrArg (fun w => w[n+1+i]?) a
  dsimp only [extract] at h
  rw [List.getElem?_ofFn,dif_pos e] at h
  have val : (marker n z)[n+1+i]?=some z[i] := by
    rw [marker,List.getElem?_append_left
    (by rw [List.length_append,List.length_replicate,List.length_cons];omega),
    List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,show n+1+i-n=i+1 by omega,List.getElem?_cons_succ,List.getElem?_eq_getElem l]
  rw [val] at h
  rw [List.getElem_ofFn]
  exact Eq.trans (congrArg (row P n z b)
    (show -Chant.base (rig P n z)+↑(header P+n+1:Nat)+↑i=
      -Chant.base q+↑(header P)+↑(n+1+i:Nat) by unfold q;omega)) (Option.some.inj h)

theorem initialAge :
    let q := rig P n z
    let x := row P n z b
    (clock P n z b).E=age 0 (input n (bodyAt P n z.length q x) (decode q x)) := by
  dsimp only
  rw [saved,literal]
  rfl

end Rule30.Copper.Cadence
