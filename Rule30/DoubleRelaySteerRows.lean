import Rule30.DoubleRelaySteerCore

/-!
All six trials use one common left extension. Independently changing
the two fourth-command control sites still restores the complete
negative half-line. The unchanged high rays are shared with Carry.
-/
namespace Rule30.Double.Relay.Steer
open Rotor Rotor.Front.Pair.Compass
open Switch (Strip)

def launch (a : Bool) := world (last (plain a)) (-256)

private def wide (a : Bool) := (input a <<< 256) |||
  0xcf60cf5ce26472d428c872bcaa4285e135e309abfed9921806dcd53d269d6167

set_option maxRecDepth 6000

variable (a : Bool)

private theorem large : Strip (launch a) (-512) (wide a) := by
  obtain ⟨w,h⟩ := world.strip (last (plain a)) (-256) (-512)
  have e := strip_after h 256
  rw [world.after,show (-256:Int)+↑(256:Nat)=0 by decide,world.zero,
      show (-512:Int)+↑(256:Nat)= -256 by decide] at e
  have g := strip_unique e (Carry.end_strip _)
  rw [← show power 256 (wide a)=Carry.ending (last (plain a)) by
    cases a <;> decide +kernel] at g
  rwa [power_inj g] at h

theorem ready : Strip (launch a) (-256) (input a) := by
  rw [show input a=wide a >>> 256 by cases a <;> decide +kernel]
  exact drop (large a) 256

variable (t : Trial)

private theorem returning :
    advance 320 (adjust (pre (wide t.bit) 512 t) 320 t) t.gate=
      Carry.ending (last t) := by
  cases t <;> decide +revert +kernel

private theorem terminal_of {x : Row} {b : Bool}
    (h : Strip x (-512) (wide t.bit)) (q : ∀ i<(18:Int), x i=launch b i) :
    output x t=seed (last t) := by
  have l := Carry.left64 (before (Carry.left64 q) t.level (by decide))
  have u : ∀ i<(18-64-64-64:Int), pending x t i=run (launch b) (64+64+64) i := by
    intro i hi
    rw [run_add,run_add,pending,point]
    split
    · rw [Switch.flip,if_neg (by omega)];exact l _ hi
    exact l _ hi
  have f := before u t.gate (by decide)
  rw [← run_add,launch,world.after,
    show (-256:Int)+↑(64+64+64+64:Nat)=0 by decide,world.zero] at f
  have r : Strip (Carry.routed x t.level) (-320) (pre (wide t.bit) 512 t) :=
    strip_after (moved (m:=448) (strip_after h 64) _) 64
  have e : Strip (output x t) (-256)
      (advance 320 (adjust (pre (wide t.bit) 512 t) 320 t) t.gate) :=
    moved (m:=320) (pointed (m:=320) r t) _
  rw [returning] at e
  funext i
  by_cases g : i< -256
  · rw [output,f i (by omega)]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -1-↑j := ⟨(-1-i).toNat,by omega⟩
    rw [seed.west,seed.west]
  have z := (e (i+256).toNat).trans (Carry.end_strip _ _).symm
  rwa [show -256+↑(i+256).toNat=i by omega] at z

theorem terminal : output (launch t.bit) t=seed (last t) :=
  terminal_of t (b:=t.bit) (large _) (fun _ _ => rfl)

theorem silent {n : Nat} (hn : 0<n) :
    Report (run (output (launch t.bit) t) n) 0 := by
  rw [terminal]
  apply seed_quiet _ hn
  cases t <;> decide +revert +kernel

theorem independent : launch true=Switch.flip (launch false) 18 := by
  let y := Switch.flip (launch false) 18
  have h : Strip y (-512) (wide true) := by
    rw [show wide true=wide false ^^^ 2^530 by decide +kernel]
    exact flipped (large false) 530
  have p : ∀ i<(18:Int), y i=launch false i := by
    intro i hi
    exact if_neg (by omega)
  have f : Strip y (-256) (input true) := by
    rw [show input true=wide true >>> 256 by decide +kernel]
    exact drop h 256
  have end_y : run y 256=seed (last (plain true)) := by
    rw [(ordinary f).2.2.2.2.2]
    exact terminal_of (.two) h p
  funext i
  let j := min i 18
  obtain ⟨u,g⟩ := world.strip (last (plain true)) (-256) j
  obtain ⟨v,k⟩ := world.strip (last (plain false)) (-256) j
  have w := flipped k (18-j).toNat
  rw [show j+↑(18-j).toNat=18 by unfold j;omega] at w
  change Strip y j _ at w
  have r := strip_after g 256
  have s := strip_after w 256
  rw [end_y] at s
  rw [world.after,show (-256:Int)+↑(256:Nat)=0 by decide,world.zero] at r
  rw [power_inj (strip_unique r s)] at g
  have z := (g (i-j).toNat).trans (w _).symm
  rwa [show j+↑(i-j).toNat=i by unfold j;omega] at z

/-- A separate perturbation of the stored control bit, outside the
six gate experiments. It also restores the left clock. -/
def reversed := Switch.flip (run (launch false) 128) 26

def reversedCode := power 128 (input false) ^^^ 2^154

theorem reversed_strip : Strip reversed (-128) reversedCode :=
  flipped (strip_after (ready false) 128) 154

theorem reversed_terminal : run reversed 128=seed (power 128 reversedCode) := by
  have v : Strip reversed (-384) (power 128 (wide false) ^^^ 2^410) :=
    flipped (strip_after (large false) 128) 410
  have e := strip_after v 128
  rw [show power 128 (power 128 (wide false) ^^^ 2^410)=
    Carry.ending (power 128 reversedCode) by decide +kernel] at e
  funext i
  by_cases h : i< -256
  · have g : run reversed 128 i=run (run (launch false) 128) 128 i := by
      apply light_cone
      intro j _ p
      exact if_neg (by omega)
    rw [g,← run_add,launch,world.after,show (-256:Int)+↑(128+128:Nat)=0 by decide,world.zero]
    obtain ⟨j,rfl⟩ : ∃ j : Nat, i= -1-↑j := ⟨(-1-i).toNat,by omega⟩
    rw [seed.west,seed.west]
  have z := (e (i+256).toNat).trans (Carry.end_strip _ _).symm
  rwa [show -384+↑(128:Nat)+↑(i+256).toNat=i by omega, show -256+↑(i+256).toNat=i by omega] at z

private theorem clear : ∀ k : Fin 63,
    (power k.val (patch 64 (code t) t.gate) >>> (63-k.val))%512≠167 := by
  cases t <;> decide +revert +kernel

theorem between (k : Nat) (hk : k<63) :
    Report (run (Pulse.drive (pending (launch t.bit) t) t.gate) k) 0 := by
  have g := drop (strip_after (driven (m:=64) (pending_strip (t:=t) (ready _))
    t.gate) k) (63-k)
  rw [show (1:Int)-↑(64:Nat)+↑k+↑(63-k:Nat)=0 by omega] at g
  apply Report.absent
  rw [alarm_word g]
  exact clear t ⟨k,hk⟩

/-- The complete response from the fourth physical gate onward,
including the perturbed rows. -/
theorem response (k : Nat) :
    Report (run (Pulse.drive (pending (launch t.bit) t) t.gate) k)
      (if k=63 then (target t).tag else 0) := by
  by_cases p : k<63
  · rw [if_neg (by omega)];exact between _ _ p
  by_cases r : k=63
  · rw [if_pos r,r]
    exact (measure (t:=t) (ready _)).2.2.1.report
  rw [if_neg r,show k=63+(k-63) by omega,run_add]
  exact silent t (by omega)

def atTick (z : Int) := world (last (plain a)) (z-256)
def row (i : Int) := atTick a (64*i)

theorem after (z : Int) (n : Nat) : run (atTick a z) n=atTick a (z+n) := by
  rw [atTick,world.after,atTick,show z-256+↑n=z+↑n-256 by omega]

theorem start : atTick a 0=launch a := rfl

theorem forward (n : Nat) : atTick a ↑n=run (launch a) n := by
  rw [← start,after,Int.zero_add]

theorem step_row (i : Int) : run (row a i) 64=row a (i+1) := by
  rw [row,after,row,show 64*i+↑(64:Nat)=64*(i+1) by omega]

/-- The first three commands agree with Carry on every site at or
to the right of the station. This extends to the entire moving ray
for positive and negative times. -/
theorem shared (z : Int) : ∀ j≥z-192, atTick a z j=Carry.atTick a z j := by
  have x := drop (ready a) 64
  have y := drop (Carry.ready a) 64
  rw [show input a >>> 64=Carry.input a >>> 64 by cases a <;> decide +kernel,← start] at x
  rw [← Carry.start] at y
  intro j hj
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=z-192+↑k := ⟨(j-z+192).toNat,by omega⟩
  by_cases h : 0≤z
  · obtain ⟨n,rfl⟩ : ∃ n : Nat, z=↑n := ⟨z.toNat,by omega⟩
    have e := (strip_after x n k).trans (strip_after y n k).symm
    rwa [after,Carry.after,Int.zero_add,show -256+↑(64:Nat)+(n:Int)=n-192 by omega] at e
  obtain ⟨u,p⟩ := world.strip (last (plain a)) (z-256) (z-192)
  obtain ⟨v,q⟩ := world.strip (Carry.finalWord a a true) (z-256) (z-192)
  change Strip (atTick a z) (z-192) u at p
  change Strip (Carry.atTick a z) (z-192) v at q
  have e := strip_after p (-z).toNat
  have f := strip_after q (-z).toNat
  rw [after,show z+↑(-z).toNat=0 by omega,show z-192+↑(-z).toNat= -192 by omega] at e
  rw [Carry.after,show z+↑(-z).toNat=0 by omega,show z-192+↑(-z).toNat= -192 by omega] at f
  rw [power_inj ((strip_unique e x).trans (strip_unique f y).symm)] at p
  exact (p k).trans (q k).symm

end Rule30.Double.Relay.Steer
