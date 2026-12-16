import Rule30.CopperCadenceResume

/-! Store the continuation literally to the east of the eight physical appendants. The extra cells only carry data and do not enter the raw appendant lookup. -/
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

def marker (n : Nat) (z : Word) := List.replicate n true++(false::z)++[true]
def bundle (P : Word) (n : Nat) (z : Word) : CTS.Program :=
  ⟨1,by decide,fun _ => Queue.Fast.raw (Chant.program P)++marker n z⟩
def rig (P : Word) (n : Nat) (z : Word) : Socket := ⟨bundle P n z,K n,delta n,0⟩
def row (P : Word) (n : Nat) (z : Word) (b : Bool) :=
  Chant.board (rig P n z) (input n z b)
def clock (P : Word) (n : Nat) (z : Word) (b : Bool) :=
  Chant.reader (rig P n z) (input n z b)
def header (P : Word) := (Queue.Fast.raw (Chant.program P)).length

variable (P : Word) (n : Nat) (z : Word) (b : Bool)

theorem flat : Queue.Fast.raw (rig P n z).prog=
    Queue.Fast.raw (Chant.program P)++marker n z := by
  change ([Queue.Fast.raw (Chant.program P)++marker n z] : List Word).flatten=_
  rw [List.flatten_cons,List.flatten_nil,List.append_nil]

theorem width : (rig P n z).width=header P+n+z.length+2 := by
  rw [Socket.width,flat,List.length_append,marker,List.length_append,List.length_append,
    List.length_replicate,List.length_cons,List.length_singleton,header]
  omega

theorem loadedWhen {q : Socket} (u : Word) {p : CTS.Program} {w : Word}
    (e : Queue.Fast.raw q.prog=Queue.Fast.raw p++w) :
    Queue.Binary.Loaded (Chant.reader q u) p := by
  unfold Queue.Binary.Loaded Queue.Binary.table
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro i h l
  rw [List.getElem_ofFn]
  change Chant.seed q u (0+↑i)=_
  rw [Int.zero_add,Chant.header _ _ _ (by omega),Socket.base,if_neg (by omega),
    show (↑i:Int).toNat=i by omega,e,List.getElem?_append_left l,List.getElem?_eq_getElem l]
  rfl

theorem loaded : Queue.Binary.Loaded (clock P n z b) (Chant.program P) :=
  loadedWhen (input n z b) (flat P n z)

def extract (x : Row) (u : Int) (m t : Nat) :=
  List.ofFn fun i : Fin t => x (u+↑m+↑i.val)

theorem storedWhen {q : Socket} (u : Word) {f w : Word}
    (e : Queue.Fast.raw q.prog=f++w) :
    extract (Chant.board q u) (-Chant.base q) f.length w.length=w := by
  unfold extract
  apply List.ext_getElem
  · rw [List.length_ofFn]
  intro j _ h
  rw [List.getElem_ofFn]
  change Chant.board q u (-Chant.base q+↑f.length+↑j)=_
  rw [Chant.board,place,
    show Chant.base q+(-Chant.base q+↑f.length+↑j)=↑(f.length+j:Nat) by omega,
    Chant.header _ _ _ (by omega),Socket.base,if_neg (by omega),show (↑(f.length+j:Nat):Int).toNat=f.length+j by omega,
    e,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_eq_getElem h]
  rfl

theorem stored :
    let q := rig P n z
    extract (row P n z b) (-Chant.base q) (header P) (marker n z).length=marker n z :=
  storedWhen (input n z b) (flat P n z)

end Rule30.Copper.Cadence
