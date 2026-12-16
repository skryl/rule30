import Rule30.WatchHeadCanalSoloLockResult

/-! A rearming 11-tick sender. The 32-bit active words can
remain live or turn a later signal into a westbound packet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
open Quick.Seven.Library
open Steer (Present)
open Packet (Has)
set_option Elab.async false
set_option maxRecDepth 5500

open Plan.Packed (join)
open Steer.Cone (anyOf choices)

def A := 0x2a9c7f2a
def B := 0xea9c7f2a
def C := 0x9e9c7f2a
def D := 0xde9c7f2a
def F := 0x5e9c7f2a
def closed := Steer.body true

structure Prefix (x : Row) (j : Int) (n w : Nat) : Prop where
  west : ∀i<j,x i=Steer.wall j i
  packet : Has x j n w

abbrev Check (n w m : Nat) (v : List Nat) :=
  anyOf (22+n) (join 1 22 0xc2ce6 w) 11 (12+m) (v.map (join 1 12 0x30b))=true

variable {x : Row} {j : Int} {n w m : Nat}

theorem Prefix.next (h : Prefix x j n w) {v : List Nat} (ok : Check n w m v) :
    ∃a∈v,Prefix (run x 11) (j+1) m a := by
  have p : Has x (j-22) 22 0xc2ce6 := by
    intro i hi
    rw [h.west _ (by omega),Steer.wall,show j-22+↑i-j=↑i-22 by omega]
    exact (show ∀i : Fin 22,(0xc2ce6:Nat).testBit i.val=Steer.base (↑i.val-22)
      by decide +kernel) ⟨i,hi⟩
  have q := h.packet
  rw [show j=j-22+↑(22:Nat) by omega] at q
  obtain ⟨a,e,f⟩ := choices (p.append q) ok
  obtain ⟨r,z,rfl⟩ := List.mem_map.mp e
  obtain ⟨lo,hi⟩ := f.split
  rw [show j-22+↑(11:Nat)+↑(12:Nat)=j+1 by omega] at hi
  refine ⟨r,z,?_,hi⟩
  intro i il
  by_cases l : i<j-11
  · have g : run x 11 i=run (Steer.wall j) 11 i :=
      light_cone (fun k _ _ => h.west _ (by omega))
    rw [g,Steer.run_wall]
    unfold Steer.wall Steer.base
    congr 2;omega
  let k := (i-(j-11)).toNat
  have g : k<12 := by unfold k;omega
  rw [show i=j-22+↑(11:Nat)+↑k by unfold k;omega,←lo k g,
    Steer.wall,show j-22+↑(11:Nat)+↑k-(j+1)=↑k-12 by omega]
  exact (show ∀i : Fin 12,(0x30b:Nat).testBit i.val=Steer.base (↑i.val-12)
    by decide +kernel) ⟨k,g⟩

theorem Prefix.forced (h : Prefix x j n w) {a : Nat} (ok : Check n w m [a]) :
    Prefix (run x 11) (j+1) m a := by
  obtain ⟨b,e,f⟩ := h.next ok
  rw [List.mem_singleton] at e
  exact e ▸ f

theorem Prefix.shorten (h : Prefix x j n w) {v : Nat}
    (l : m≤n) (e : Packet.agree m w v=true) : Prefix x j m v :=
  ⟨h.west,h.packet.replace l e⟩

theorem Prefix.shield (h : Prefix x j n w) (t : Nat) (i : Int) (e : i+↑t<j) :
    run x t i=Steer.wall (j+25*↑t) i := by
  rw [←Steer.run_wall]
  exact light_cone (fun l _ _ => h.west _ (by omega))

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Solo.Armed
