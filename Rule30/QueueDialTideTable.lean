import Rule30.QueueDialTideStep

/-! An increasing strip width gives a uniform high on every ray residue. The path starts on the ordinary ten-bit pulse, including every eastern extension. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
open Pulse (Word)
open Fast (Clock raw shape)
open Ruler (frame)
open Flare (bit Base same)
open Flare.Focus.Path (state live plus successor)
open Binary (age parse Move elapsed)
open Flare.Mill (trace double splice)
open Flare.Mill.Socket (Hit Quiet)
set_option maxRecDepth 4096

open ForwardLoom.Bobbin (X Y source)
open ForwardLoom.Bobbin.Fifo (letters children)
open ForwardLoom.Bobbin.Fifo.Depth (tree)
open Copper.Loom (joined)
open Seal (Layout)
open Flare.Mill.Socket (deadline)
local notation "bob" => ForwardLoom.Bobbin.source
local notation "steps" => HiddenTile.Ivy.Fifo.line bob
local notation "loadXY" => ForwardLoom.Bobbin.Fifo.load
set_option maxHeartbeats 500000

open Flare (back pass)
open Center.Reverse (word)
set_option maxRecDepth 6000

def path : List Shape := [
  ⟨10,[320]⟩,
  ⟨11,[864, 1376, 1888]⟩,
  ⟨11,[609]⟩,
  ⟨11,[946, 1970]⟩,
  ⟨11,[318]⟩,
  ⟨11,[962, 1986]⟩,
  ⟨11,[204]⟩,
  ⟨12,[375, 2423, 3447]⟩,
  ⟨12,[1569, 2593, 3617]⟩,
  ⟨12,[882, 2930]⟩,
  ⟨12,[574, 2622]⟩,
  ⟨12,[1858, 2882, 3906]⟩,
  ⟨12,[718]⟩,
  ⟨13,[1650, 5746, 7794]⟩,
  ⟨13,[1853, 5949]⟩,
  ⟨13,[2501, 4549, 6597]⟩,
  ⟨13,[5336, 7384]⟩,
  ⟨13,[1868, 5964]⟩,
  ⟨13,[751, 4847]⟩,
  ⟨14,[1569, 7713, 9761, 13857, 15905]⟩,
  ⟨14,[1764, 5860, 9956, 14052]⟩,
  ⟨14,[2622, 4670, 10814, 12862, 14910]⟩,
  ⟨14,[5767, 13959, 16007]⟩,
  ⟨14,[712, 4808, 13000]⟩,
  ⟨14,[3321, 15609]⟩,
  ⟨15,[1807, 5903, 18191, 22287, 30479]⟩,
  ⟨15,[4896, 8992, 21280, 25376]⟩,
  ⟨15,[13808, 15856, 24048, 30192, 32240]⟩,
  ⟨15,[2097, 10289]⟩,
  ⟨15,[7258, 11354, 23642, 27738]⟩,
  ⟨15,[3478, 19862]⟩,
  ⟨16,[5362, 29938, 38130, 54514, 62706]⟩,
  ⟨16,[11836, 28220, 44604, 60988]⟩,
  ⟨16,[9031, 25415, 41799, 58183]⟩,
  ⟨16,[27345, 60113]⟩,
  ⟨16,[10842, 43610]⟩,
  ⟨16,[22422, 55190]⟩,
  ⟨17,[20722, 53490, 86258, 119026]⟩,
  ⟨17,[45630, 111166]⟩,
  ⟨17,[40770, 106306]⟩,
  ⟨17,[115405]⟩,
  ⟨17,[26229]⟩,
  ⟨17,[96040]⟩,
  ⟨18,[70124, 201196]⟩,
  ⟨18,[226383]⟩,
  ⟨18,[71409]⟩,
  ⟨18,[222260]⟩,
  ⟨18,[81494]⟩,
  ⟨18,[231335]⟩,
  ⟨19,[51384, 313528]⟩,
  ⟨19,[195353, 457497]⟩,
  ⟨19,[133551, 395695]⟩,
  ⟨19,[408896]⟩,
  ⟨19,[214368]⟩,
  ⟨19,[186977]⟩,
  ⟨19,[150450, 412594]⟩,
  ⟨19,[520510]⟩,
  ⟨19,[7106]⟩,
  ⟨19,[20684]⟩,
  ⟨19,[55671, 317815]⟩,
  ⟨19,[171553, 433697]⟩,
  ⟨19,[189298, 451442]⟩,
  ⟨19,[289342]⟩,
  ⟨19,[437058]⟩,
  ⟨19,[348878]⟩,
  ⟨19,[351858]⟩,
  ⟨19,[165693]⟩,
  ⟨19,[182725, 444869]⟩,
  ⟨19,[326872]⟩,
  ⟨19,[460620]⟩,
  ⟨19,[201455]⟩,
  ⟨19,[114209, 376353]⟩,
  ⟨19,[67300, 329444]⟩,
  ⟨19,[231998, 363070, 494142]⟩,
  ⟨19,[112263]⟩,
  ⟨19,[168648, 430792]⟩,
  ⟨19,[392441]⟩,
  ⟨19,[263951]⟩,
  ⟨19,[267040]⟩,
  ⟨19,[409072]⟩,
  ⟨19,[428081]⟩,
  ⟨19,[187482]⟩,
  ⟨19,[298390]⟩,
  ⟨19,[513266]⟩,
  ⟨19,[44604]⟩,
  ⟨19,[107335, 369479]⟩,
  ⟨19,[92881, 355025]⟩,
  ⟨19,[207450, 338522, 469594]⟩,
  ⟨19,[251798]⟩,
  ⟨19,[20722, 282866]⟩,
  ⟨19,[111166, 373310]⟩,
  ⟨19,[171842, 302914, 433986]⟩,
  ⟨19,[377549, 508621]⟩,
  ⟨19,[26229, 288373]⟩,
  ⟨19,[96040, 358184]⟩,
  ⟨19,[201196, 332268, 463340]⟩,
  ⟨19,[226383]⟩,
  ⟨19,[71409, 333553]⟩,
  ⟨19,[222260, 484404]⟩,
  ⟨19,[81494, 343638]⟩,
  ⟨19,[231335, 493479]⟩,
  ⟨19,[51384, 313528]⟩,
  ⟨19,[195353, 457497]⟩,
  ⟨19,[133551, 395695]⟩,
  ⟨19,[408896]⟩,
  ⟨19,[214368]⟩,
  ⟨19,[186977]⟩,
  ⟨19,[150450, 412594]⟩,
  ⟨19,[520510]⟩,
  ⟨19,[7106]⟩,
  ⟨19,[20684]⟩,
  ⟨19,[55671, 317815]⟩,
  ⟨19,[171553, 433697]⟩,
  ⟨19,[189298, 451442]⟩,
  ⟨19,[289342]⟩,
  ⟨19,[437058]⟩,
  ⟨19,[348878]⟩,
  ⟨19,[351858]⟩]
def slots : List Nat := [3, 5, 6, 3, 7, 4, 6, 6, 7, 7, 11, 12, 9, 13, 10, 12, 12, 14, 13, 17, 15, 16, 17, 20, 18, 20, 18, 23, 20, 24, 21, 23, 22, 33, 25, 27, 25, 29, 28, 29, 29, 31, 29, 32, 30, 32, 32, 33, 33, 35, 37, 35, 38, 36, 38, 38, 41, 39, 43, 41, 42, 43, 48, 44, 46, 44, 49, 46, 56, 47, 49, 48, 54, 51, 53, 51, 57, 63]

def layer (t : Nat) := path.getD t ⟨0,[]⟩
def slot (d : Nat) := slots.getD d 0
def time (d : Nat) := 52+slot d
def pos (d : Nat) := slot d+slot d/2-d

set_option maxHeartbeats 6000000 in
theorem checks : ∀t : Fin 117,Safe (Flare.phase t.val) (decide (t.val%2=1))
    (layer t.val) (layer (t.val+1))=true := by decide +kernel

set_option maxHeartbeats 4000000 in
theorem ready : ∀i : Fin 78,
    let d := i.val
    let t := time d
    let j := pos d
    t≤117 ∧ slot d≤d+4 ∧ t+t/2=78+d+j ∧
    j<(layer t).width ∧ Flare.bit (47+40*↑t-↑(78+d:Nat))=false ∧
    (layer t).values.all (fun v => v.testBit j)=true := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Tide
