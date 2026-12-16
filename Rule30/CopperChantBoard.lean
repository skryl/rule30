import Rule30.CopperChantRail

/-! Normalize the receiver to sites 0 and 1 between fixed periodic tails. Both starts agree on the full receiver side before the conversion. -/
namespace Rule30.Copper.Chant
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal
open Pulse (Word)
open Ruler (frame)
open Track.Latch.Pair (payload)
open GuardFork (Socket)
set_option Elab.async false
set_option maxRecDepth 4096

variable (q : Socket) (u : Word)

def links := 2*q.tick+2
def base := stationAt q-41*↑(links q)
def port : Int := 32+41*↑(links q)
def due := q.tick+1+(72+129*links q)
def board := place (seed q u) (base q)
def floor : Int := -41*↑(13-(4+(links q-(q.tick+1)))%13:Nat)
def count := (↑q.width-base q-floor q-1).toNat
def patch := List.ofFn fun i : Fin (count q) => board q u (floor q+1+↑i.val)

def encoding : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start _ := floor q+1
  data := patch q

theorem pos : base q+port q=stationAt q+32 := by unfold base port;omega

theorem reserved : q.tick+1<links q := by unfold links;omega

theorem shifted : Lower (board q u) (floor q) 0 := by
  let extra := 13-(4+(links q-(q.tick+1)))%13
  have g := (Coupler.downstream (wallAt q u) (links q-(q.tick+1)+extra)).phase
    (u:=0) (by unfold extra;omega)
  have := reserved q
  intro i
  rw [board,place,show base q+(floor q-↑i)=
    line q-41*↑(links q-(q.tick+1)+extra:Nat)-↑i by unfold floor base line extra;omega,g]

theorem support (i : Int) (h : ↑q.width-base q≤i) : board q u i=false := by
  rw [board,place,header _ _ _ (by omega),q.north _ (by omega)]

private theorem zeroTail (j : Nat) : (⟨[false],by decide⟩ : Period).read j=false := by
  simp [Period.read]

theorem installed : (encoding q).row u=board q u := by
  funext i
  rw [Encoding.row]
  dsimp only [encoding,patch]
  by_cases h : i≤floor q
  · rw [if_pos (by omega),wall_read]
    have z := shifted q u (floor q+1-i-1).toNat
    rw [show floor q-↑(floor q+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show floor q+1+↑(i-(floor q+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn,count] at a
  rw [support q u i (by omega)]
  exact zeroTail _

theorem physical (t : Nat) (i : Int) :
    frame (board q u) t (i-base q)=frame (seed q u) t i := by
  rw [board,frame,frame,translate]
  congr 1
  omega

theorem prior (v : Word) {t : Nat} (h : t≤q.tick+1) {i : Int} (a : i≤41) :
    run (board q u) t i=run (board q v) t i := by
  let z := stationAt q-41*↑(q.tick+1-t:Nat)
  have fixed (w : Word) : Lower (run (seed q w) t) z 4 := by
    apply rewound
    rw [←run_add,Nat.add_sub_of_le h]
    exact (panel q w).1
  let n := (z-(base q+i)).toNat
  have e : base q+i=z-↑n := by
    have := reserved q
    unfold n z base
    omega
  rw [board,board,translate,translate,e]
  exact (fixed u n).trans (fixed v n).symm

end Rule30.Copper.Chant
