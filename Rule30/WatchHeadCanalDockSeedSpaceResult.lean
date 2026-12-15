import Rule30.WatchHeadCanalDockSeedSpaceScan

/-! A local qualifier checks the upper record marker before reporting
tap 4. The later hit has a different signature. No clock input enters
this function. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed.Space
open Compass.Pulse (Word)
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def sample (x : Row) : Option (Nat × Bool) :=
  if Tag.read x=4 then (if x (-7) then none else some (4,!x 0))
  else if Tag.number x=6390507 ∧ x 0=false then some (10,true) else none

theorem number {x : Row} {z : Nat} (h : Top x 1 z) : Tag.number x=z%2^23 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Tag.number,Plan.Packed.pack_bit,Nat.testBit_mod_two_pow,h]

theorem late {x : Row} (p : Tag.number x=6390507) (h : x 0=false) : detector.fires x := by
  rw [matchesAt]
  intro i
  by_cases e : i.val=0
  · rw [e,Int.natCast_zero,Int.add_zero,h];decide
  have q := congrArg (fun z => Nat.testBit z (i.val-1)) p
  dsimp only at q
  rw [Tag.number,Plan.Packed.pack_bit,decide_eq_true (by omega : i.val-1<23),Bool.true_and,
    show (1:Int)+↑(i.val-1:Nat)=0+↑i.val by omega] at q
  exact q.trans ((by decide +kernel : ∀ i : Fin 15, i.val≠0 →
    (6390507:Nat).testBit (i.val-1)=(1494:Nat).testBit i.val) i e)

theorem absent {x : Row} (p : Tag.read x≠4) (h : ¬detector.fires x) : sample x=none := by
  rw [sample,if_neg p,if_neg (fun e => h (late e.1 e.2))]

theorem prior (a : Bool) (v : Word) (t : Nat) (h : t<2*first a v) :
    sample (run (board (a::v)) t)=none :=
  absent (by rw [(earlier a v t h).2];decide) (earlier a v t h).1

theorem firstRead (a : Bool) (v : Word) :
    sample (run (board (a::v)) (2*first a v))=(tape a v).head?.map (fun b => (4,b)) := by
  have h := (found a v).2.2.1
  rw [Tag.sample] at h
  split at h
  · contradiction
  rw [Option.some.injEq,Prod.mk.injEq] at h
  simp only [sample,if_pos h.1,h.2,empty,value]
  cases tape a v <;> simp

private theorem blank : slide (run initial 16) (-64) (-7)=true := by
  have h := (empty false []).mpr rfl
  rw [forward,show age [false]+2*first false []=16 by decide +kernel,
    show displacement [false]= -64 by decide +kernel] at h
  exact h

theorem silent (t : Nat) : sample (slide (run initial t) (-64))=none := by
  by_cases e : t=16
  · rw [e,sample,if_pos ((at64 _).mpr rfl),blank,if_pos rfl]
  exact absent (mt (at64 _).mp e) (dark t)

theorem emptyRead {w : Word} (h : displacement w= -64) (t : Nat) :
    sample (run (board w) t)=none := by rw [forward,h,silent]

theorem zeroRead (t : Nat) :
    sample (run (board [false,false]) t)=if t=6 then some (4,false) else none := by
  split
  · subst t
    exact firstRead false [false]
  rename_i e
  apply absent _ (quiet (.inl (by decide)) _)
  rw [forward,show displacement [false,false]=0 by decide +kernel,
    show ∀ x, slide x 0=x by intro x;funext i;rw [slide,Int.add_zero],ne_eq,at0,
    show age [false,false]=74 by decide +kernel]
  omega

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem second : sample (run live.x 7090)=some (10,true) := by
  have h : Top (run live.x 7090) 1 (Ray.walk z10 7090 >>> 1) := (finish top10).higher 1
  rw [sample,if_neg last,number h,arrival10.2.2]
  decide +kernel

theorem track (t : Nat) (l : t≤7090) :
    sample (run live.x t)=if t=770 then some (4,false) else
      if t=7090 then some (10,true) else none := by
  split
  · subst t
    rw [row]
    exact firstRead true [false]
  rename_i a
  split
  · subst t;exact second
  exact absent (mt (at10 t (by omega)).mp a) (arrival10.1 _ (by omega))

theorem trackSupplied (t : Nat) (l : t≤6326) :
    sample (run (board [false,false,true]) t)=if t=6 then some (4,false) else
      if t=6326 then some (10,true) else none := by
  by_cases h : t<6
  · rw [prior false [false,true] t h,if_neg (by omega),if_neg (by omega)]
  have e : run live.x (770+(t-6))=run (board [false,false,true]) t := by
    rw [row]
    exact (identical [false] (t-6)).trans (by rw [show 6+(t-6)=t by omega];rfl)
  rw [←e,track _ (by omega)]
  simp only [show (770+(t-6)=770) = (t=6) from propext (by omega),
    show (770+(t-6)=7090) = (t=6326) from propext (by omega)]

private def triple : Word := [false,false,false]
private def bits := Ray.walk seed (age triple) >>> 5383

private theorem tripleTop : Top (board triple) (-↑(1022:Nat)) bits := by
  have p := (Seed.top.run (age triple)).higher 5383
  intro i
  have q := p i
  rw [frame] at q
  rw [board,slide,show -↑(1022:Nat)+(↑i:Int)+displacement triple=
    -6479+↑(5383:Nat)+↑i+↑(age triple) by
    rw [show displacement triple=512 by decide +kernel,
      show age triple=586 by decide +kernel];omega]
  exact q

theorem rejects :
    let x := board [false,false,false]
    detector.fires (run x 1022) ∧
    ∀ t≤1022, sample (run x t)=if t=6 then some (4,false) else none := by
  intro x
  refine ⟨extra.2,?_⟩
  intro t l
  by_cases e : t=1022
  · subst t
    have p : Top (run x 1022) 1 (Ray.walk bits 1022 >>> 1) := (finish tripleTop).higher 1
    rw [sample,Tag.top p,number p]
    decide +kernel
  split
  · subst t;exact firstRead false [false,false]
  rename_i n
  apply absent _ (extra.1 _ (by omega))
  exact mt (read (b:=1016) tripleTop (by decide +kernel) t (by omega)).mp (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed.Space
